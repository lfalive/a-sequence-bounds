import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section
namespace WindowPatches

variable {S T W : Finset ℕ} {J : Finset ℕ} {P V A : ℕ → Finset ℕ} {r b : ℕ}

/-- Directed conflicts, each neighbour counted once. -/
def total (V : ℕ → Finset ℕ) (S : Finset ℕ) :=
  ∑ i ∈ S, (V i ∩ S).card

def Covers (P : ℕ → Finset ℕ) (J : Finset ℕ) (V : ℕ → Finset ℕ)
    (S : Finset ℕ) :=
  (∀ i ∈ S, ∀ j ∈ V i ∩ S, ∃ t ∈ J, i ∈ P t ∧ j ∈ P t) ∧
    ∀ i ∈ S, (J.filter fun t => i ∈ P t).card ≤ 2

def forks (V : ℕ → Finset ℕ) (S : Finset ℕ) :=
  ∑ i ∈ S, (V i ∩ S).card * ((V i ∩ S).card - 1)

/-- Two colours allow the two columns to be estimated separately. -/
def ForkBound (V : ℕ → Finset ℕ) (W : Finset ℕ) (r : ℕ) :=
  0 < r ∧ ∃ (A B : ℕ → Finset ℕ),
    (∀ i ∈ W, V i ∩ W ⊆ A i ∪ B i) ∧ forks A W ≤ r^3 ∧ forks B W ≤ r^3

lemma fork_point (r d : ℕ) : r*d ≤ r^2 + d*(d-1) := by
  by_cases h : d ≤ r
  · exact (Nat.mul_le_mul_left _ h).trans (by rw [sq]; omega)
  rw [Nat.mul_comm r d]
  exact (Nat.mul_le_mul_left _ (show r ≤ d-1 by omega)).trans (by omega)

lemma one_side (hp : 0 < r) (hh : forks V W ≤ r^3) (hu : T ⊆ W) :
    total V T ≤ 2*r*T.card := by
  by_cases he : T.card ≤ r
  · calc
      _ ≤ ∑ _i ∈ T, 2*r := sum_le_sum (fun _ _ =>
          (card_le_card inter_subset_right).trans (by omega))
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  have ht : forks V T ≤ forks V W := by
    unfold forks
    apply le_trans _ (sum_le_sum_of_subset hu)
    refine sum_le_sum fun i _ => ?_
    have h := card_le_card (inter_subset_inter_left (s := V i) hu)
    exact Nat.mul_le_mul h (Nat.sub_le_sub_right h _)
  have h₁ : r^3 ≤ T.card * r^2 := by
    simpa only [show r^3 = r*r^2 by ring] using
      Nat.mul_le_mul_right (r^2) (not_le.mp he).le
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ ∑ i ∈ T, (r^2 + (V i ∩ T).card * ((V i ∩ T).card - 1)) := by
      rw [total,mul_sum]
      exact sum_le_sum fun _ _ => fork_point _ _
    _ = T.card*r^2 + forks V T := by rw [sum_add_distrib,sum_const,smul_eq_mul];rfl
    _ ≤ T.card*r^2 + T.card*r^2 := Nat.add_le_add_left (ht.trans (hh.trans h₁)) _
    _ = _ := by ring

lemma limit (hh : ForkBound V W r) (S : Finset ℕ) :
    total V (S ∩ W) ≤ 4*r*(S ∩ W).card := by
  obtain ⟨hp,A,B,h,h₁,h₂⟩ := hh
  let U := S ∩ W
  have hu : U ⊆ W := inter_subset_right
  calc
    _ ≤ ∑ i ∈ U, ((A i ∩ U).card + (B i ∩ U).card) := by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro j hj
      obtain ⟨hj,ht⟩ := mem_inter.mp hj
      rcases mem_union.mp (h i (hu hi) (mem_inter.mpr ⟨hj,hu ht⟩)) with hA|hB
      · exact mem_union_left _ (mem_inter.mpr ⟨hA,ht⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hB,ht⟩)
    _ = total A U + total B U := sum_add_distrib
    _ ≤ 2*r*U.card + 2*r*U.card := Nat.add_le_add (one_side hp h₁ hu) (one_side hp h₂ hu)
    _ = _ := by ring

lemma combined (hh : Covers P J V S) (hb : ∀ t ∈ J, ForkBound V (P t) r)
    (ht : T ⊆ S) : total V T ≤ 2*(4*r)*T.card := by
  have pay (i : ℕ) (hi : i ∈ T) :
      (V i ∩ T).card ≤ ∑ t ∈ J, if i ∈ P t then (V i ∩ (T ∩ P t)).card else 0 := by
    let L := fun t => if i ∈ P t then V i ∩ (T ∩ P t) else ∅
    have hs : V i ∩ T ⊆ J.biUnion L := by
      intro j hj
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
      obtain ⟨t,ht',hi',hj'⟩ := hh.1 i (ht hi) j (mem_inter.mpr ⟨h₁,ht h₂⟩)
      apply mem_biUnion.mpr
      refine ⟨t,ht',?_⟩
      rw [show L t = _ from ite_eq_left hi']
      exact mem_inter.mpr ⟨h₁,mem_inter.mpr ⟨h₂,hj'⟩⟩
    apply (card_le_card hs).trans
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro t _
    by_cases h : i ∈ P t <;> simp [L,h]
  have cap : ∑ t ∈ J, (T ∩ P t).card ≤ 2*T.card := by
    simp_rw [show ∀ t, (T ∩ P t).card = ∑ i ∈ T, if i ∈ P t then 1 else 0 from by
      intro t;rw [← sum_filter,filter_mem_eq_inter];simp]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ T, 2 := by
        apply sum_le_sum
        intro i hi
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
        exact hh.2 i (ht hi)
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  unfold total
  apply (sum_le_sum pay).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ J, (4*r) * (T ∩ P t).card := by
      apply sum_le_sum
      intro t h
      rw [← sum_filter,filter_mem_eq_inter]
      exact limit (hb t h) T
    _ ≤ _ := by
      rw [← mul_sum]
      exact (Nat.mul_le_mul_left (4*r) cap).trans_eq (by ring)

lemma small (hh : Covers P J V S) (hb : ∀ t ∈ J, ForkBound V (P t) r)
    (ht : T ⊆ S) (hne : T.Nonempty) :
    ∃ i ∈ T, (V i ∩ T).card ≤ 2*(4*r) := by
  by_contra! h
  have he : ∑ _i ∈ T, 2*(4*r) < total V T :=
    sum_lt_sum_of_nonempty hne h
  rw [sum_const,smul_eq_mul,mul_comm] at he
  exact he.not_ge (combined hh hb ht)

/-- A list choice surviving all remaining two-row constraints. -/
theorem finish (hh : Covers P J V S) (hb : ∀ t ∈ J, ForkBound V (P t) r)
    (hs : ∀ i j, j ∈ V i ↔ i ∈ V j)
    (hi : ∀ i, i ∉ V i)
    (ban : ℕ → ℕ → ℕ → Finset ℕ)
    (hc : ∀ i j x y, x ∈ ban i j y ↔ y ∈ ban j i x)
    (hd : ∀ i j y, (ban i j y).card ≤ b)
    (ha : ∀ i ∈ S, 2*(4*r)*b < (A i).card) :
    ∃ f : ℕ → ℕ, (∀ i ∈ S, f i ∈ A i) ∧
       ∀ i ∈ S, ∀ j ∈ V i ∩ S, f i ∉ ban i j (f j) := by
  suffices ∀ T ⊆ S, ∃ f : ℕ → ℕ, (∀ i ∈ T, f i ∈ A i) ∧
       ∀ i ∈ T, ∀ j ∈ V i ∩ T, f i ∉ ban i j (f j) from this S (Subset.refl _)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht
    rcases T.eq_empty_or_nonempty with e|h
    · exact ⟨id,by simp [e]⟩
    obtain ⟨i,h₁,h₂⟩ := small hh hb ht h
    obtain ⟨f,hf,hg⟩ := ih _ (erase_ssubset h₁) ((erase_subset i T).trans ht)
    let U := (V i ∩ T).biUnion fun j => ban i j (f j)
    have hU : U.card < (A i).card := by
      apply lt_of_le_of_lt _ (ha i (ht h₁))
      apply card_biUnion_le.trans
      apply (sum_le_sum (s:=V i ∩ T) (fun j _ => hd i j (f j))).trans
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ h₂
    obtain ⟨x,hx,hx'⟩ := not_subset.mp (fun h => hU.not_ge (card_le_card h))
    let g := fun j => if j=i then x else f j
    have ok : ∀ j ∈ V i ∩ T, g i ∉ ban i j (g j) := by
      intro j hj
      have hn : j ≠ i := fun h => hi i (h ▸ (mem_inter.mp hj).1)
      simp only [g,ite_true,hn,ite_false]
      exact fun he => hx' (mem_biUnion.mpr ⟨j,hj,he⟩)
    refine ⟨g,?_,?_⟩
    · intro j hj
      by_cases eq : j = i
      · simpa [g,eq] using hx
      simpa [g,eq] using hf j (mem_erase.mpr ⟨eq,hj⟩)
    intro j hj k hk
    by_cases e : j = i
    · subst j; exact ok k hk
    obtain ⟨hk₁,hk₂⟩ := mem_inter.mp hk
    by_cases d : k = i
    · subst k
      exact fun h => ok j (mem_inter.mpr ⟨(hs j i).mp hk₁,hj⟩) ((hc _ _ _ _).mp h)
    simpa [g,e,d] using hg j (mem_erase.mpr ⟨e,hj⟩) k
      (mem_inter.mpr ⟨hk₁,mem_erase.mpr ⟨d,hk₂⟩⟩)

end WindowPatches
