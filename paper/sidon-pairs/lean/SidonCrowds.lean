import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Partial sums with many completions

The finite incidence inequalities use natural-number bounds. No asymptotic
matching theorem is assumed or formalized here. -/

open Finset
open scoped Classical
noncomputable section
namespace SidonCrowds

variable {A B U : Finset ℤ} {m k X L : ℕ}

def dif (p : ℤ × ℤ) := p.1 - p.2

def pairs (T : Finset (ℤ × ℤ)) := (T ×ˢ T).filter fun p => dif p.1 = dif p.2

lemma pairs_iff {T : Finset (ℤ × ℤ)} {x : (ℤ × ℤ) × ℤ × ℤ} :
    x ∈ pairs T ↔ (x.1 ∈ T ∧ x.2 ∈ T) ∧ dif x.1 = dif x.2 := by
  rw [pairs,mem_filter,mem_product]

lemma collision {T : Finset (ℤ × ℤ)} (h : ∀ z ∈ T, dif z ∈ A) :
    T.card^2 ≤ A.card * (pairs T).card := by
  let n (x : ℤ) := (T.filter fun p => dif p = x).card
  have he : T.card = ∑ x ∈ A, n x := card_eq_sum_card_fiberwise h
  have hp : (pairs T).card = ∑ x ∈ A, n x ^ 2 := by
    rw [card_eq_sum_card_fiberwise (s:=pairs T) (t:=A) (f:=fun p => dif p.1)
      (fun _ hp => h _ (pairs_iff.mp hp).1.1)]
    apply sum_congr rfl
    intro x _
    rw [sq]
    unfold n
    rw [← card_product]
    apply congrArg Finset.card
    ext p
    simp only [mem_filter,pairs_iff,mem_product]
    grind
  rw [he,hp]
  simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℕ)) n

def off (U B : Finset ℤ) :=
  (pairs (U ×ˢ B)).filter fun x => x.1.1 ≠ x.2.1

def active (A B U : Finset ℤ) := (U ×ˢ B).filter fun x => dif x ∈ A

def fibres (A B : Finset ℤ) (s : ℤ) := (B.filter fun y => s-y ∈ A).card

lemma total (A B U : Finset ℤ) :
    ∑ s ∈ U, fibres A B s = (active A B U).card := by
  have hh : (active A B U).card = ∑ s ∈ U, ((active A B U).filter fun p => p.1=s).card :=
    card_eq_sum_card_fiberwise (f:=Prod.fst) fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  rw [hh]
  apply sum_congr rfl
  intro s hs
  unfold fibres
  refine card_bij' (fun y _ => (s,y)) (fun p _ => p.2) ?_ ?_ (fun _ _ => rfl) ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs,(mem_filter.mp hy).1⟩,
      (mem_filter.mp hy).2⟩,rfl⟩
  · rintro ⟨t,y⟩ hy
    obtain ⟨hp,he⟩ := mem_filter.mp hy
    change t=s at he
    subst t
    exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  intro z hz
  exact Prod.ext (mem_filter.mp hz).2.symm rfl

/-- Count the diagonal only on pairs that pass the first-row test. -/
lemma diagonal (A B U : Finset ℤ) :
    (pairs (active A B U)).card ≤
      (active A B U).card + (off U B).card := by
  let T := active A B U
  have hs : pairs T ⊆ T.diag ∪ off U B := by
    intro x hx
    obtain ⟨⟨h₁,h₂⟩,he⟩ := pairs_iff.mp hx
    by_cases hh : x.1.1 = x.2.1
    · apply mem_union_left
      exact mem_diag.mpr ⟨h₁,Prod.ext hh (by unfold dif at he;omega)⟩
    exact mem_union_right _ (mem_filter.mpr ⟨pairs_iff.mpr
      ⟨⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1⟩,he⟩,hh⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by rw [diag_card]))

theorem diagonal_cs (A B U : Finset ℤ) :
    (∑ s ∈ U, fibres A B s)^2 ≤ A.card * ((∑ s ∈ U, fibres A B s) + (off U B).card) := by
  rw [total]
  exact (collision (T:=active A B U) (A:=A) (fun _ h => (mem_filter.mp h).2)).trans
    (Nat.mul_le_mul_left _ (diagonal A B U))

theorem charge (ha : A.card ≤ m) (hb : (off U B).card ≤ X) (hl : m*X ≤ L^2) :
    ∑ s ∈ U, fibres A B s ≤ m+L := by
  have h := (diagonal_cs A B U).trans (Nat.mul_le_mul ha (Nat.add_le_add_left hb _))
  by_contra! hn
  have hs : L < ∑ s ∈ U, fibres A B s := by omega
  have he := Nat.mul_lt_mul_of_pos_left (show m+L < ∑ s ∈ U, fibres A B s from hn)
    (show 0 < ∑ s ∈ U, fibres A B s by omega)
  rw [Nat.mul_add] at h he
  have ht := Nat.mul_le_mul_right L hs.le
  rw [sq] at hl h
  rw [Nat.mul_comm _ m] at he
  omega

variable {ι : Type} {F : Finset ι} {V W : ι → Finset ℤ} {θ : ℕ}

def thin (B : Finset ℤ) (k X : ℕ) :=
  ∀ U : Finset ℤ, U.card ≤ k → (off U B).card ≤ X

def load (F : Finset ι) (V W : ι → Finset ℤ) (z : ℤ) :=
  ∑ i ∈ F, fibres (V i) (W i) z

def hot (F : Finset ι) (V W : ι → Finset ℤ) (θ : ℕ) (U : Finset ℤ) :=
  U.filter fun z => θ ≤ load F V W z

/-- A small set of partial sums may support too many completions. -/
theorem scarce (hv : ∀ i ∈ F, (V i).card ≤ m) (hw : ∀ i ∈ F, thin (W i) k X)
    (hl : m*X ≤ L^2) (ht : F.card*(m+L) < k*θ) (U : Finset ℤ) :
    (hot F V W θ U).card < k := by
  by_contra! hn
  obtain ⟨T,hT,hk⟩ := exists_subset_card_eq hn
  apply ht.not_ge
  calc
    k*θ = ∑ _ ∈ T, θ := by simp [hk]
    _ ≤ ∑ s ∈ T, load F V W s := sum_le_sum (fun _ hs => (mem_filter.mp (hT hs)).2)
    _ = ∑ i ∈ F, ∑ s ∈ T, fibres (V i) (W i) s := by unfold load; rw [sum_comm]
    _ ≤ ∑ _ ∈ F, (m+L) := sum_le_sum (fun i hi => charge (hv i hi) (hw i hi T hk.le) hl)
    _ = F.card*(m+L) := by simp

/-- Deleting every heavy sum creates only a small two-row charge. -/
theorem trim (hv : ∀ i ∈ F, (V i).card ≤ m) (hw : ∀ i ∈ F, thin (W i) k X)
    (hl : m*X ≤ L^2) (ht : F.card*(m+L) < k*θ)
    (ha : A.card ≤ m) (hb : thin B k X) (U : Finset ℤ) :
    (∑ s ∈ hot F V W θ U, fibres A B s) ≤ m+L ∧
    ∀ s ∈ U \ hot F V W θ U, load F V W s < θ := by
  refine ⟨charge ha (hb _ (scarce hv hw hl ht U).le) hl,?_⟩
  intro s hs
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hs
  exact lt_of_not_ge (fun he => h₂ (mem_filter.mpr ⟨h₁,he⟩))

def relief (L : ℕ) (s : Finset ι) (cost : ι → ℕ) :=
  s.filter fun v => L ≤ cost v

/-- Per-row trimming also works for nonuniform lists of potential conflicts. -/
lemma fraction (s : Finset ι) (cost : ι → ℕ) :
    (relief L s cost).card * L ≤ ∑ v ∈ s, cost v := by
  let T := relief L s cost
  calc
    _ = ∑ _ ∈ T, L := by simp [T]
    _ ≤ ∑ v ∈ T, cost v := sum_le_sum (fun _ h => (mem_filter.mp h).2)
    _ ≤ ∑ v ∈ s, cost v := sum_le_sum_of_subset (filter_subset _ _)

/-- A multiplicity bound is required only for nonzero differences. -/
def bounded (B : Finset ℤ) (b : ℕ) :=
  ∀ z : ℤ, z ≠ 0 → ((B ×ˢ B).filter fun p => dif p = z).card ≤ b

lemma off_bound {b : ℕ} (h : bounded B b) (U : Finset ℤ) :
    (off U B).card ≤ U.card^2 * b := by
  let row (p : (ℤ × ℤ) × ℤ × ℤ) := (p.1.1,p.2.1)
  have hm : ∀ p ∈ off U B, row p ∈ U ×ˢ U := by
    intro p hp
    obtain ⟨⟨hx,hy⟩,_⟩ := pairs_iff.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨(mem_product.mp hx).1,(mem_product.mp hy).1⟩
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _ ∈ U ×ˢ U, b := by
      apply sum_le_sum
      rintro ⟨a,c⟩ _
      by_cases he : a=c
      · have hz : ((off U B).filter fun p => row p = (a,c)) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro p hp
          obtain ⟨ht,heq⟩ := mem_filter.mp hp
          simp only [row,Prod.mk.injEq] at heq
          exact (mem_filter.mp ht).2 (heq.1.trans (he.trans heq.2.symm))
        rw [hz,card_empty]
        exact Nat.zero_le _
      refine le_trans ?_ (h (a-c) (sub_ne_zero.mpr he))
      apply card_le_card_of_injOn (fun p => (p.1.2,p.2.2))
      · intro p hp
        obtain ⟨ht,heq⟩ := mem_filter.mp hp
        obtain ⟨⟨hx,hy⟩,hj⟩ := pairs_iff.mp (mem_filter.mp ht).1
        refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hx).2,(mem_product.mp hy).2⟩,?_⟩
        simp only [row,Prod.mk.injEq,dif] at heq hj ⊢
        omega
      intro p hp q hq heq
      have h₁ := (mem_filter.mp hp).2
      have h₂ := (mem_filter.mp hq).2
      simp only [row,Prod.mk.injEq] at h₁ h₂ heq
      exact Prod.ext (Prod.ext (h₁.1.trans h₂.1.symm) heq.1)
        (Prod.ext (h₁.2.trans h₂.2.symm) heq.2)
    _ = _ := by simp [sq]

theorem thin_of_bounded {b : ℕ} (h : bounded B b) (k : ℕ) : thin B k (k^2*b) :=
  fun U hu => (off_bound h U).trans (Nat.mul_le_mul_right b (Nat.pow_le_pow_left hu 2))

def energy (B : Finset ℤ) := (pairs (B ×ˢ B)).card

theorem energy_of_bounded {b : ℕ} (h : bounded B b) :
    energy B ≤ (1+b)*B.card^2 := by
  let T := B ×ˢ B
  have hs : pairs T ⊆ T.diag ∪ off B B := by
    intro p hp
    by_cases he : p.1.1 = p.2.1
    · have hu := pairs_iff.mp hp
      have := hu.2
      unfold dif at this
      exact mem_union_left _ (mem_diag.mpr ⟨hu.1.1,Prod.ext he (by omega)⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,he⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_left (off_bound h B) _).trans
  rw [diag_card,card_product]
  exact le_of_eq (by ring)

/-- If there are fewer clusters than middle rows, two rows in one cluster
force a mixed sum equal to a prescribed total. The labels of the rows are
the prescribed totals themselves. -/
theorem blocked {T I C : Finset ℤ} {g x : ℤ → ℤ}
    (hi : I ⊆ T) (hc : C.card < I.card) (hg : ∀ i ∈ I, g i ∈ C)
    (hnear : ∀ i ∈ I, ∀ j ∈ I, g i = g j → j + (x i - x j) ∈ T)
    (hleft : Set.InjOn x T) (hright : Set.InjOn (fun t => t - x t) T)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, x i ≠ j - x j)
    (hs : ∀ i ∈ T, ∀ j ∈ T, ∀ s ∈ T, x i + (j - x j) = x s + (s - x s) →
      x i = x s ∨ x i = s - x s) : False := by
  apply hc.not_ge
  apply card_le_card_of_injOn g hg
  intro i h₁ j h₂ he
  let t := j + (x i - x j)
  have ht : t ∈ T := hnear i h₁ j h₂ he
  have ha : x i + (j - x j) = x t + (t - x t) := by unfold t; ring
  have hx := (hs i (hi h₁) j (hi h₂) t ht ha).resolve_right (hsep i (hi h₁) t ht)
  have hj : j - x j = t - x t := by omega
  exact (hleft (hi h₁) ht hx).trans (hright (hi h₂) ht hj).symm

end SidonCrowds
