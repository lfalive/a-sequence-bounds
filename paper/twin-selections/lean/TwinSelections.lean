module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring
public import SidonSubsets
public import Mathlib.Data.Finset.Powerset

/-! Distinct subset sums in two lists with a prescribed sum in each row. -/
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace TwoDecoders

variable {f : ℕ → ℕ} {S A B D : Finset ℕ} {n p q : ℕ}

def Reads (f : ℕ → ℕ) (S : Finset ℕ) :=
  ∀ A ⊆ S, ∀ B ⊆ S, (∑ a ∈ A, f a) = (∑ a ∈ B, f a) → A = B

def Covers (f : ℕ → ℕ) (S D : Finset ℕ) :=
  ∀ A ⊆ S, ∀ B ⊆ S, (∑ a ∈ B, f a) < (∑ a ∈ A, f a) →
    (∑ a ∈ A, f a) - (∑ a ∈ B, f a) ∈ D

def grow (D : Finset ℕ) (p : ℕ) :=
  insert p (D ∪ D.image (· + p) ∪ D.image (fun i => (i-p)+(p-i)))

lemma grow_size (D : Finset ℕ) (p : ℕ) : (grow D p).card ≤ 3*D.card+1 := by
  unfold grow
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_union_le _ _).trans ?_
  have h := card_union_le D (D.image (· + p))
  have h' := card_image_le (s:=D) (f:=fun i => i+p)
  have h'' := card_image_le (s:=D) (f:=fun i => (i-p)+(p-i))
  omega

lemma erase_part (h : A ⊆ insert n S) : A.erase n ⊆ S := by
  intro a ha
  have ht := mem_erase.mp ha
  exact (mem_insert.mp (h ht.2)).resolve_left ht.1

lemma split_sum (f : ℕ → ℕ) (A : Finset ℕ) (n : ℕ) :
    (∑ a ∈ A, f a) = (∑ a ∈ A.erase n, f a) + if n ∈ A then f n else 0 := by
  split
  · exact (sum_erase_add _ _ (by assumption)).symm
  · rw [erase_eq_of_notMem (by assumption),Nat.add_zero]

lemma larger (h : Covers f S D) (ha : A ⊆ S) (hb : B ⊆ S) (p : ℕ)
    (hu : (∑ a ∈ B, f a) < (∑ a ∈ A, f a) + p) :
    (∑ a ∈ A, f a) + p - (∑ a ∈ B, f a) ∈ grow D p := by
  rcases lt_trichotomy (∑ a ∈ A, f a) (∑ a ∈ B, f a) with ht|ht|ht
  · exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨_,h B hb A ha ht,by omega⟩))
  · exact mem_insert.mpr (Or.inl (by omega))
  exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image.mpr
    ⟨_,h A ha B hb ht,by omega⟩)))

lemma grow_cover (h : Covers f S D) (n : ℕ) : Covers f (insert n S) (grow D (f n)) := by
  intro A ha B hb hu
  have ha' := erase_part ha
  have hb' := erase_part hb
  rw [split_sum f A n,split_sum f B n] at hu ⊢
  by_cases hx : n ∈ A <;> by_cases hy : n ∈ B <;> simp only [hx,hy,↓reduceIte,Nat.add_zero] at hu ⊢
  · rw [Nat.add_sub_add_right]
    exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (h _ ha' _ hb' (by omega))))
  · exact larger h ha' hb' (f n) hu
  · exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
      ⟨_,h _ ha' _ hb' (by omega),by omega⟩))
  exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (h _ ha' _ hb' hu)))

lemma shield (f : ℕ → ℕ) (S : Finset ℕ) :
    ∃ D, Covers f S D ∧ 2*D.card+1 ≤ 3^S.card := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅,?_,by decide⟩
    intro A ha B hb hu
    rw [subset_empty.mp ha,subset_empty.mp hb] at hu
    exact (lt_irrefl _ hu).elim
  | @insert n S hn ih =>
    obtain ⟨D,hD,hc⟩ := ih
    refine ⟨grow D (f n),grow_cover hD n,?_⟩
    rw [card_insert_of_notMem hn,pow_succ]
    have := grow_size D (f n)
    omega

lemma read_more (h : Reads f S) (hc : Covers f S D) (hp : 0 < f n) (he : f n ∉ D) :
    Reads f (insert n S) := by
  intro A ha B hb hsum
  have ha' := erase_part ha
  have hb' := erase_part hb
  rw [split_sum f A n,split_sum f B n] at hsum
  have hiff : n ∈ A ↔ n ∈ B := by
    constructor
    · intro ha
      by_contra hb
      simp only [ha,hb,↓reduceIte] at hsum
      have h' := hc _ hb' _ ha' (by omega)
      exact he (by convert h' using 1;omega)
    intro hb
    by_contra ha
    simp only [ha,hb,↓reduceIte] at hsum
    have h' := hc _ ha' _ hb' (by omega)
    exact he (by convert h' using 1;omega)
  rw [if_congr hiff rfl rfl] at hsum
  have heu := h _ ha' _ hb' (Nat.add_right_cancel hsum)
  ext i
  by_cases hi : i = n
  · exact hi ▸ hiff
  have hi' : i ∈ A.erase n ↔ i ∈ B.erase n := by rw [heu]
  simpa [hi] using hi'

lemma read_update (h : Reads f S) (hc : Covers f S D) (hn : n ∉ S)
    (hp : 0 < p) (he : p ∉ D) : Reads (Function.update f n p) (insert n S) := by
  have hh {A : Finset ℕ} (hA : A ⊆ S) :
      (∑ i ∈ A, Function.update f n p i) = ∑ i ∈ A, f i :=
    sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (hA hi) hn) _ _
  apply read_more (D := D)
  · intro A ha B hb heq
    rw [hh ha,hh hb] at heq
    exact h _ ha _ hb heq
  · intro A ha B hb heq
    rw [hh ha,hh hb] at heq ⊢
    exact hc _ ha _ hb heq
  · simpa using hp
  simpa using he

theorem select (L : ℕ → Finset ℕ) (rows : ℕ → ℕ)
    (hp : ∀ i ∈ S, ∀ x ∈ L i, 0 < x ∧ x < rows i)
    (hl : ∀ i ∈ S, 3^(S.card-1) ≤ (L i).card) :
    ∃ f g : ℕ → ℕ, (∀ i ∈ S, f i ∈ L i ∧ g i = rows i - f i) ∧ Reads f S ∧ Reads g S := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨id,id,by simp,by simp [Reads],by simp [Reads]⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, Nat.add_sub_cancel] at hl
    obtain ⟨f,g,hfg,hf,hg⟩ := ih
      (fun j hj => hp _ (mem_insert_of_mem hj))
      (fun j hj => (Nat.pow_le_pow_right (by decide) (Nat.sub_le S.card 1)).trans
        (hl j (mem_insert_of_mem hj)))
    obtain ⟨D,hD,hd⟩ := shield f S
    obtain ⟨E,hE,he⟩ := shield g S
    have hc : (D ∪ E.image (rows i - ·)).card < (L i).card := by
      refine (card_union_le _ _).trans_lt ?_
      have hu := card_image_le (s:=E) (f:=fun y => rows i - y)
      have := hl i (mem_insert_self i S)
      omega
    obtain ⟨x,hx,hfree⟩ := exists_mem_notMem_of_card_lt_card hc
    obtain ⟨hx₀,hx₁⟩ := hp i (mem_insert_self i S) x hx
    have hxf : x ∉ D := fun h => hfree (mem_union_left _ h)
    have hxg : rows i - x ∉ E := fun h => hfree
      (mem_union_right _ (mem_image.mpr ⟨_,h,by omega⟩))
    refine ⟨Function.update f i x,Function.update g i (rows i-x),?_,
      read_update hf hD hi hx₀ hxf,read_update hg hE hi (by omega) hxg⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simpa
    have hji := ne_of_mem_of_not_mem hj hi
    simpa [Function.update_of_ne hji] using hfg j hj

end TwoDecoders
end
end

/-! Reversible order of intervals, subset-sum recovery and the exceptional intercepts. -/
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace TwoDecoders

variable {S A B : Finset ℕ} {D s i p : ℕ} {r x : ℕ → ℕ}

def stepSum (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 2*stepSum D j + D*2^j

def cap (D j : ℕ) := stepSum D j + D*2^j

theorem double_prefix (D s : ℕ) : 2*stepSum D s = s*D*2^s := by
  induction s with
  | zero => simp [stepSum]
  | succ j h =>
    rw [stepSum,h,pow_succ]
    ring

lemma prefixes (D s : ℕ) : (∑ j ∈ range s, cap D j) = stepSum D s := by
  induction s with
  | zero => simp [stepSum]
  | succ j h =>
    rw [sum_range_succ,h,cap,stepSum]
    omega

def Ordered (r : ℕ → ℕ) (S : Finset ℕ) (s : ℕ) :=
  Set.InjOn r ↑S ∧ ∀ i ∈ S, r i < s

def Within (D : ℕ) (r x : ℕ → ℕ) (S : Finset ℕ) :=
  ∀ i ∈ S, stepSum D (r i) < x i ∧ x i ≤ cap D (r i)

lemma bounded (hr : Set.InjOn r ↑S) (hx : Within D r x S)
    (ha : A ⊆ S) (ht : ∀ i ∈ A, r i < s) :
    (∑ i ∈ A, x i) ≤ stepSum D s := by
  calc
    _ ≤ ∑ i ∈ A, cap D (r i) := sum_le_sum (fun i h => (hx i (ha h)).2)
    _ = ∑ j ∈ A.image r, cap D j := (sum_image (fun _ h _ k => hr (ha h) (ha k))).symm
    _ ≤ ∑ j ∈ range s, cap D j := sum_le_sum_of_subset (by
      intro j hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (ht _ ha))
    _ = _ := prefixes D s

lemma unequal (hr : Set.InjOn r ↑S) (hx : Within D r x S)
    (ha : A ⊆ S) (hb : B ⊆ S) (hi : i ∈ A) (hd : Disjoint A B)
    (hh : ∀ j ∈ B, r j ≤ r i) :
    (∑ j ∈ B, x j) < ∑ j ∈ A, x j := by
  have hlt (j) (hj : j ∈ B) : r j < r i := by
    apply lt_of_le_of_ne (hh j hj)
    intro he
    exact disjoint_left.mp hd ((hr (hb hj) (ha hi) he).symm ▸ hi) hj
  exact (bounded hr hx hb hlt).trans_lt ((hx i (ha hi)).1.trans_le
     (single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) hi))

theorem inside_read (hr : Set.InjOn r ↑S) (hx : Within D r x S) : Reads x S := by
  intro A ha B hb h
  by_contra hn
  have hne : ((A \ B) ∪ (B \ A)).Nonempty := by
    by_contra hem
    apply hn
    apply Subset.antisymm
    · intro i hi
      by_contra h'
      exact hem ⟨i,mem_union_left _ (mem_sdiff.mpr ⟨hi,h'⟩)⟩
    intro i hi
    by_contra h'
    exact hem ⟨i,mem_union_right _ (mem_sdiff.mpr ⟨hi,h'⟩)⟩
  obtain ⟨i,hi,hh⟩ := exists_max_image _ r hne
  have eq : (∑ a ∈ A \ B, x a) = ∑ b ∈ B \ A, x b := by
    have he := sum_sdiff (f:=x) (inter_subset_left (s₁:=A) (s₂:=B))
    have he' := sum_sdiff (f:=x) (inter_subset_right (s₁:=A) (s₂:=B))
    have h1 : A \ (A ∩ B) = A \ B := by ext; simp
    have h2 : B \ (A ∩ B) = B \ A := by ext; simp
    rw [h1] at he
    rw [h2] at he'
    omega
  have hd : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr (fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1)
  rcases mem_union.mp hi with hi|hi
  · exact (unequal hr hx (sdiff_subset.trans ha) (sdiff_subset.trans hb) hi hd
      (fun j hj => hh _ (mem_union_right _ hj))).ne eq.symm
  exact (unequal hr hx (sdiff_subset.trans hb) (sdiff_subset.trans ha) hi hd.symm
    (fun j hj => hh _ (mem_union_left _ hj))).ne eq

variable [Fact p.Prime]

def zone (p D i : ℕ) := (Ioc (stepSum D i) (cap D i)).image (fun y : ℕ => (y : ZMod p))

lemma cast_unique {u v : ℕ} (hu : u < p) (hv : v < p) (he : (u : ZMod p) = v) : u = v := by
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using congrArg ZMod.val he

lemma cap_le (hi : i < s) (D : ℕ) : cap D i ≤ stepSum D s := by
  rw [← prefixes]
  exact single_le_sum (f:=cap D) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

lemma zone_size (hi : i < s) (hp : stepSum D s < p) :
    (zone p D i).card = D*2^i := by
  have hu := (cap_le hi D).trans_lt hp
  unfold zone
  rw [card_image_of_injOn]
  · simp [cap]
  intro a ha b hb h
  exact cast_unique ((mem_Ioc.mp ha).2.trans_lt hu) ((mem_Ioc.mp hb).2.trans_lt hu) h

omit [Fact p.Prime] in
lemma zone_mem (hi : i < s) (hp : stepSum D s < p) (y : ZMod p) (h : y ∈ zone p D i) :
    stepSum D i < y.val ∧ y.val ≤ cap D i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  have hv := mem_Ioc.mp hx
  rwa [ZMod.val_natCast,Nat.mod_eq_of_lt (hv.2.trans_lt ((cap_le hi D).trans_lt hp))]

def avoid (p s U : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (Icc 1 s).biUnion fun h => ((range (U+1)).image (fun j : ℕ => (j : ZMod p)/(h : ZMod p))) ∪
    ((range (U+1)).image (fun j : ℕ => -(j : ZMod p)/(h : ZMod p)))

lemma avoid_bound (p s U : ℕ) [Fact p.Prime] : (avoid p s U).card ≤ s*(2*(U+1)) := by
  unfold avoid
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc 1 s, 2*(U+1) := by
      apply sum_le_sum
      intro i _
      apply (card_union_le _ _).trans
      rw [two_mul]
      exact Nat.add_le_add (card_image_le.trans (card_range _).le)
        (card_image_le.trans (card_range _).le)
    _ = _ := by simp

lemma offset {a c h U : ℕ} {b : ZMod p}
    (hs : s < p) (hb : b ∉ avoid p s U) (ha : a ≤ U) (hc : c ≤ U)
    (hh : 1 ≤ h) (hh' : h ≤ s) (he : (h : ZMod p) * b = (a : ZMod p)-c) : False := by
  have hn : (h : ZMod p) ≠ 0 :=
    fun he => (by have := cast_unique (hh'.trans_lt hs) (by omega : 0 < p) (by simpa using he); omega)
  apply hb
  refine mem_biUnion.mpr ⟨h,mem_Icc.mpr ⟨hh,hh'⟩,mem_union.mpr ?_⟩
  rcases le_total c a with h|h
  · left
    exact mem_image.mpr ⟨a-c,mem_range.mpr (by omega),(div_eq_iff hn).mpr
      (by rw [Nat.cast_sub h,mul_comm,he])⟩
  right
  exact mem_image.mpr ⟨c-a,mem_range.mpr (by omega),(div_eq_iff hn).mpr
    (by rw [Nat.cast_sub h, neg_sub,mul_comm,he])⟩

def coord (a b : ZMod p) (x : ℕ → ℕ) (i : ℕ) := (a*(x i : ZMod p) + b).val

lemma coord_sum (a b : ZMod p) (x : ℕ → ℕ) (A : Finset ℕ) :
    ((∑ i ∈ A, coord a b x i : ℕ) : ZMod p) = a * ((∑ i ∈ A, x i : ℕ) : ZMod p) + A.card * b := by
  simp only [coord,Nat.cast_sum,ZMod.natCast_zmod_val,sum_add_distrib,sum_const,nsmul_eq_mul,mul_sum]

theorem decode {a b : ZMod p} (hs : S.card = s) (hr : Ordered r S s)
    (hu : s < p) (hp : stepSum D s < p) (hb : b ∉ avoid p s (stepSum D s))
    (hx : ∀ i ∈ S, a*(x i : ZMod p) + b ∈ zone p D (r i)) : Reads x S := by
  have h : Within D r (coord a b x) S := fun i hi => zone_mem (hr.2 i hi) hp _ (hx i hi)
  intro A ha B hc he
  have hA := bounded hr.1 h ha (fun i hi => hr.2 _ (ha hi))
  have hB := bounded hr.1 h hc (fun i hi => hr.2 _ (hc hi))
  have had : A.card ≤ s := (card_le_card ha).trans hs.le
  have hbd : B.card ≤ s := (card_le_card hc).trans hs.le
  have y := coord_sum a b x A
  have z := coord_sum a b x B
  rw [he] at y
  rcases lt_trichotomy A.card B.card with hd|hd|hd
  · exact (offset (h:=B.card-A.card) hu hb hB hA (by omega) (by omega)
      (by rw [Nat.cast_sub hd.le,sub_mul,y,z,add_sub_add_left_eq_sub])).elim
  · apply inside_read hr.1 h _ ha _ hc
    apply cast_unique (hA.trans_lt hp) (hB.trans_lt hp)
    rw [y,z,hd]
  exact (offset (h:=A.card-B.card) hu hb hA hB (by omega) (by omega)
      (by rw [Nat.cast_sub hd.le,sub_mul,y,z,add_sub_add_left_eq_sub])).elim

end TwoDecoders
end
end

/-! The probability of missing all rows with two affine tests.
    The proof reuses the one-coordinate moments of SidonSubsets. -/

@[expose] public section

open Finset SidonSubsets
open scoped Classical
noncomputable section
namespace TwinHits

variable {p : ℕ} [Fact p.Prime]

abbrev Trial (p : ℕ) := ZMod p × ZMod p
abbrev Ω (p : ℕ) := Trial p × Trial p

def event (f g : ℕ → ZMod p) (A B : Finset (ZMod p)) (i : ℕ) (w : Ω p) : ℕ :=
  hit A (f i) w.1 * hit B (g i) w.2

lemma single (f g : ℕ → ZMod p) (A B : Finset (ZMod p)) (i : ℕ) :
    ∑ w, event f g A B i w = p^2 * (A.card*B.card) := by
  rw [Fintype.sum_prod_type]
  simp only [event, ← mul_sum, single_mass,ZMod.card, ← sum_mul]
  ring

lemma joint {f g : ℕ → ZMod p} (A B : Finset (ZMod p)) {i j : ℕ}
    (hf : f i ≠ f j) (hg : g i ≠ g j) :
    ∑ w, event f g A B i w*event f g A B j w = (A.card*B.card)^2 := by
  have h (u v : Trial p) :
      event f g A B i (u,v)*event f g A B j (u,v) =
      (hit A (f i) u * hit A (f j) u) * (hit B (g i) v * hit B (g j) v) := by
    unfold event
    dsimp only
    ring
  rw [Fintype.sum_prod_type]
  simp only [h,← mul_sum,joint_mass B hg,← sum_mul,joint_mass A hf,mul_pow]

def totalHits (S : Finset ℕ) (f g : ℕ → ZMod p) (A B : Finset (ZMod p))
    (w : Ω p) : ℕ := ∑ i ∈ S, event f g A B i w

lemma first_moment (S : Finset ℕ) (f g : ℕ → ZMod p) (A B : Finset (ZMod p)) :
    ∑ w, totalHits S f g A B w = S.card*(p^2*(A.card*B.card)) := by
  unfold totalHits
  rw [sum_comm]
  simp [single]

lemma second_moment (S : Finset ℕ) (f g : ℕ → ZMod p)
    (hf : Set.InjOn f (↑S : Set ℕ)) (hg : Set.InjOn g (↑S : Set ℕ))
    (A B : Finset (ZMod p)) :
    ∑ w, totalHits S f g A B w ^ 2 =
      S.card*((S.card-1)*(A.card*B.card)^2 + p^2*(A.card*B.card)) := by
  simp only [totalHits, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine (sum_congr rfl ?_).trans (show ∑ _ ∈ S,
    ((S.card-1)*((A.card*B.card)*(A.card*B.card))+p*p*(A.card*B.card)) = _ by simp)
  intro i hi
  rw [sum_comm,← sum_erase_add _ _ hi]
  have h (j : ℕ) (hj : j ∈ S.erase i) :
      ∑ w, event f g A B j w*event f g A B i w = (A.card*B.card)^2 :=
    joint A B (fun he => (mem_erase.mp hj).1 (hf (mem_erase.mp hj).2 hi he))
      (fun he => (mem_erase.mp hj).1 (hg (mem_erase.mp hj).2 hi he))
  have hd (w) : event f g A B i w*event f g A B i w = event f g A B i w := by
    unfold event hit
    split <;> split <;> simp
  rw [sum_eq_card_nsmul h, card_erase_of_mem hi, smul_eq_mul]
  simp only [hd,single,sq]

lemma arithmetic {n a q m : ℕ} (hm : m ≤ q^2)
    (h : (n*(q*a))^2 ≤ (q^2-m)*(n*((n-1)*a^2+q*a))) :
    m*n*a ≤ q^3 := by
  by_cases hn : n*a = 0
  · rw [mul_assoc,hn,mul_zero]
    exact Nat.zero_le _
  have hn' : 0 < n*a := Nat.pos_of_ne_zero hn
  have h' : (n*(q*a))^2 ≤ (q^2-m)*(n*(n*a^2+q*a)) := by
    exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)))
  apply le_of_mul_le_mul_right _ hn'
  have h₁ := congrArg (fun x : ℕ => x*(n*(n*a^2+q*a))) (Nat.sub_add_cancel hm)
  nlinarith only [h', h₁, Nat.zero_le (m*n*q*a)]

/-- Miss count for all pairs of affine maps, with denominators cleared. -/
theorem miss (S : Finset ℕ) (f g : ℕ → ZMod p)
    (hf : Set.InjOn f (↑S : Set ℕ)) (hg : Set.InjOn g (↑S : Set ℕ))
    (A B : Finset (ZMod p)) :
    ((Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      fun w => ∀ i ∈ S, ¬ (w.1.1 * f i + w.1.2 ∈ A ∧ w.2.1 * g i + w.2.2 ∈ B)).card
      * S.card * (A.card * B.card) ≤ (p^2)^3 := by
  let M := (univ : Finset (Ω p)).filter fun w => ∀ i ∈ S,
    ¬ (w.1.1 * f i + w.1.2 ∈ A ∧ w.2.1 * g i + w.2.2 ∈ B)
  let D := (univ : Finset (Ω p)) \ M
  have hc : (univ : Finset (Ω p)).card = (p^2)^2 := by
    simp only [Ω, Trial, card_univ, Fintype.card_prod, ZMod.card,sq]
  have hm : M.card ≤ (p^2)^2 := (card_le_card (subset_univ M)).trans_eq hc
  have hd : D.card = (p^2)^2 - M.card := by
    rw [show D = _ from rfl,card_sdiff_of_subset (subset_univ M),hc]
  have ht : ∑ w ∈ D, totalHits S f g A B w = ∑ w, totalHits S f g A B w := by
    apply sum_subset (subset_univ D)
    intro w hw hn
    have h : w ∈ M := by
      by_contra h
      exact hn (mem_sdiff.mpr ⟨hw,h⟩)
    refine sum_eq_zero fun i hi => ?_
    have hh := (mem_filter.mp h).2 i hi
    unfold event hit affine
    split
    · rename_i ha
      simp
      exact fun hb => hh ⟨ha,hb⟩
    · simp
  have h := sq_sum_le_card_mul_sum_sq (s := D) (f := totalHits S f g A B)
  have h₂ : ∑ w ∈ D, totalHits S f g A B w ^ 2 ≤ ∑ w, totalHits S f g A B w^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun _ _ _ => Nat.zero_le _)
  have h₃ := h.trans (Nat.mul_le_mul_left _ h₂)
  rw [ht,first_moment,second_moment S f g hf hg,hd,Nat.cast_id] at h₃
  exact arithmetic hm h₃

end TwinHits
end
end

/-! Simultaneous injective decoding of arbitrary subsets. -/
@[expose] public section
open Finset TwinHits
open scoped Classical
noncomputable section
namespace TwoDecoders

variable {s p D i : ℕ} {S : Finset ℕ} {r : ℕ → ℕ}

lemma order_exists (S : Finset ℕ) : ∃ r, Ordered r S S.card := by
  let e := S.orderIsoOfFin rfl
  let r (i : ℕ) := if h : i ∈ S then (e.symm ⟨i,h⟩).val else 0
  have he (i) (hi : i ∈ S) : r i = (e.symm ⟨i,hi⟩).val := dite_eq_left hi
  refine ⟨r,?_,fun i hi => (he i hi).trans_lt (Fin.isLt _)⟩
  intro i hi j hj h
  rw [he _ hi,he _ hj] at h
  exact congrArg Subtype.val (e.symm.injective (Fin.ext h))

def rev (s : ℕ) (r : ℕ → ℕ) (i : ℕ) := s-1-r i

lemma reverse_order (hr : Ordered r S s) : Ordered (rev s r) S s := by
  constructor
  · intro i hi j hj h
    apply hr.1 hi hj
    have h₁ := hr.2 _ hi
    have h₂ := hr.2 _ hj
    unfold rev at h
    omega
  intro i hi
  have := hr.2 _ hi
  unfold rev
  omega

def mainTerm (s : ℕ) := 32*s^5*2^s
def budget (s : ℕ) := mainTerm s + 1
def unitScale (s : ℕ) := 2*s^2*2^s
def threshold (s : ℕ) := unitScale s * (8*mainTerm s+2)

lemma room {n : ℕ} (hs : 0 < s) (hi : i < s)
    (hp : p < unitScale s*(D+2)) (hd : 8*mainTerm s < D) (hn : budget s ≤ n) :
    4*s*p^2 < n*((D*2^i)*(D*2^(s-1-i))) := by
  have h : (D*2^i)*(D*2^(s-1-i)) = D^2*2^(s-1) := by
    rw [mul_mul_mul_comm,← pow_add, Nat.add_sub_of_le (by omega : i ≤ s-1),sq D]
  have e : (2:ℕ)^s = 2^(s-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  have he : mainTerm s*(D+2)^2 ≤ budget s * D^2 := by
    unfold budget
    have hx : 4*D + 4 ≤ 8*D := by omega
    have ha := Nat.mul_le_mul_left (mainTerm s) hx
    have hb := Nat.mul_le_mul_right D hd.le
    nlinarith only [ha,hb]
  rw [h]
  calc
    _ < 4*s*(unitScale s*(D+2))^2 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left hp (by decide)) (by omega)
    _ = mainTerm s*(D+2)^2 * 2^(s-1) := by unfold mainTerm unitScale;rw [e];ring
    _ ≤ budget s * D^2 * 2^(s-1) := Nat.mul_le_mul_right _ he
    _ ≤ _ := by rw [mul_assoc];exact Nat.mul_le_mul_right _ hn

lemma scale (hs : 0 < s) (hp : threshold s ≤ p) :
    ∃ D, stepSum D s < p ∧ 4*s*(stepSum D s+1) ≤ p ∧
      p < unitScale s*(D+2) ∧ 8*mainTerm s < D := by
  let t := unitScale s
  have ht : 0 < t := by unfold t unitScale;positivity
  have ht' : 4*s ≤ t := by
    have h₁ : 2 ≤ (2:ℕ)^s := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hs
    have h₂ : s ≤ s^2 := by nlinarith
    unfold t unitScale
    calc
      _ = 2*s*2 := by ring
      _ ≤ _ := by gcongr
  let D := p/t-1
  have h₀ : 8*mainTerm s+2 ≤ p/t :=
    (Nat.le_div_iff_mul_le ht).mpr (by rw [mul_comm]; exact hp)
  have hd : 8*mainTerm s < D := by unfold D;omega
  have hl : t*(D+1) ≤ p := by
    rw [show D+1=p/t by unfold D;omega]
    exact Nat.mul_div_le _ _
  have hu : p < t*(D+2) := by
    rw [show D+2=p/t+1 by unfold D;omega]
    exact Nat.lt_mul_div_succ _ ht
  have h₁ : 4*s*(stepSum D s+1) ≤ p := by
    have h₂ : 4*s*stepSum D s = t*D := by
      calc
        _ = 2*s*(2*stepSum D s) := by ring
        _ = _ := by rw [double_prefix];unfold t unitScale;ring
    rw [mul_add,mul_one,h₂]
    rw [mul_add,mul_one] at hl
    omega
  exact ⟨D,lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ (by omega))) h₁,
      h₁,hu,hd⟩

variable [Fact p.Prime]

def safe (p s U : ℕ) [Fact p.Prime] : Finset (Ω p) :=
  let T := (univ : Finset (ZMod p)) ×ˢ (univ \ avoid p s U)
  T ×ˢ T

lemma safe_bound {U : ℕ} (hp : 4*s*(U+1) ≤ p) :
    (p^2)^2 ≤ 4*(safe p s U).card := by
  have h := avoid_bound p s U
  have h' : p ≤ 2*(p - (avoid p s U).card) := by
    rw [show 4*s*(U+1) = 2*(s*(2*(U+1))) by ring] at hp
    omega
  unfold safe
  simp only [card_product,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
  calc
    _ = (p*p)*(p*p) := by ring
    _ ≤ (p*(2*(p - (avoid p s U).card)))*(p*(2*(p - (avoid p s U).card))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left p h') (Nat.mul_le_mul_left p h')
    _ = _ := by ring

omit [Fact p.Prime] in
lemma few_bad (hs : S.card = s) (hs' : 0 < s)
    {M : ℕ → Finset (Ω p)} (hM : ∀ i ∈ S, 4*s*(M i).card < (p^2)^2) :
    4*(S.biUnion M).card < (p^2)^2 := by
  have hn : S.Nonempty := card_pos.mp (hs ▸ hs')
  have hh := sum_lt_sum_of_nonempty hn hM
  rw [← mul_sum,sum_const,smul_eq_mul,hs] at hh
  have : 4*s*(S.biUnion M).card < s*(p^2)^2 :=
    (Nat.mul_le_mul_left (4*s) card_biUnion_le).trans_lt hh
  rw [show 4*s*(S.biUnion M).card = s*(4*(S.biUnion M).card) by ring] at this
  exact Nat.lt_of_mul_lt_mul_left this

theorem combine {U : ℕ} (hs : S.card = s) (hs' : 0 < s) (hp : 4*s*(U+1) ≤ p)
    (M : ℕ → Finset (Ω p)) (hM : ∀ i ∈ S, 4*s*(M i).card < (p^2)^2) :
    ∃ w : Ω p, w.1.2 ∉ avoid p s U ∧ w.2.2 ∉ avoid p s U ∧ ∀ i ∈ S, w ∉ M i := by
  have ha := few_bad hs hs' hM
  have hb := safe_bound hp
  have hv : (S.biUnion M).card < (safe p s U).card := by omega
  obtain ⟨w,hw,hw'⟩ := exists_mem_notMem_of_card_lt_card hv
  have hr : w.1.2 ∉ avoid p s U ∧ w.2.2 ∉ avoid p s U := by simpa [safe] using hw
  exact ⟨w,hr.1,hr.2,fun i hi h => hw' (mem_biUnion.mpr ⟨i,hi,h⟩)⟩

lemma small_miss {L : Finset ℕ} (hs : 0 < s) (hi : i < s)
    (hu : stepSum D s < p) (hp : p < unitScale s*(D+2)) (hd : 8*mainTerm s < D) (hn : budget s ≤ L.card)
    {f g : ℕ → ZMod p} (hf : Set.InjOn f (↑L : Set ℕ)) (hg : Set.InjOn g (↑L : Set ℕ)) :
    4*s*((univ : Finset (Ω p)).filter fun w => ∀ j ∈ L,
      ¬ (w.1.1 * f j + w.1.2 ∈ zone p D i ∧ w.2.1 * g j + w.2.2 ∈ zone p D (s-1-i))).card <
        (p^2)^2 := by
  have hb := TwinHits.miss L f g hf hg (zone p D i) (zone p D (s-1-i))
  rw [zone_size hi hu,zone_size (i:=s-1-i) (by omega) hu] at hb
  have hw := room hs hi hp hd hn
  let X := ((univ : Finset (Ω p)).filter fun w => ∀ j ∈ L,
      ¬ (w.1.1 * f j + w.1.2 ∈ zone p D i ∧ w.2.1 * g j + w.2.2 ∈ zone p D (s-1-i))).card
  change 4*s*X < _
  change X*L.card*(D*2^i*(D*2^(s-1-i))) ≤ (p^2)^3 at hb
  rw [mul_assoc] at hb
  by_cases hz : X = 0
  · rw [hz,mul_zero]
    have := (Fact.out : p.Prime).pos
    positivity
  apply Nat.lt_of_mul_lt_mul_right (a:=p^2)
  calc
    _ = X*(4*s*p^2) := by ring
    _ < X*(L.card*((D*2^i)*(D*2^(s-1-i)))) := Nat.mul_lt_mul_of_pos_left hw (by omega)
    _ ≤ _ := hb.trans_eq (by ring)

lemma projected (L : ℕ → Finset ℕ) (F G : ℕ → ℕ → ℕ)
    (hr : Ordered r S s) (hs : S.card = s) (hs' : 0 < s)
    (hp : threshold s ≤ p) (hp' : s < p)
    (hf : ∀ i ∈ S, Set.InjOn (fun j => (F i j : ZMod p)) ↑(L i))
    (hg : ∀ i ∈ S, Set.InjOn (fun j => (G i j : ZMod p)) ↑(L i))
    (hn : ∀ i ∈ S, budget s ≤ (L i).card) :
    ∃ x : ℕ → ℕ, (∀ i ∈ S, x i ∈ L i) ∧
      Reads (fun i => F i (x i)) S ∧ Reads (fun i => G i (x i)) S := by
  obtain ⟨D,hu,hbad,hw,hd⟩ := scale hs' hp
  let M (i : ℕ) := (univ : Finset (Ω p)).filter fun w => ∀ j ∈ L i,
    ¬ (w.1.1 * (F i j : ZMod p) + w.1.2 ∈ zone p D (r i) ∧
        w.2.1 * (G i j : ZMod p) + w.2.2 ∈ zone p D (rev s r i))
  obtain ⟨w,h1,h2,h3⟩ := combine hs hs' hbad M fun i hi =>
    small_miss hs' (hr.2 i hi) hu hw hd (hn i hi) (hf i hi) (hg i hi)
  have hits : ∀ i ∈ S, ∃ j ∈ L i,
      w.1.1 * (F i j : ZMod p) + w.1.2 ∈ zone p D (r i) ∧
      w.2.1 * (G i j : ZMod p) + w.2.2 ∈ zone p D (rev s r i) := by
    intro i hi
    by_contra h
    apply h3 i hi
    exact mem_filter.mpr ⟨mem_univ _,fun j hj v => h ⟨j,hj,v⟩⟩
  choose! x hx hy using hits
  refine ⟨x,hx,?_,?_⟩
  · exact decode (a:=w.1.1) hs hr hp' hu h1 fun i hi => (hy i hi).1
  exact decode (a:=w.2.1) hs (reverse_order hr) hp' hu h2 fun i hi => (hy i hi).2

omit [Fact p.Prime] in
lemma ceiling (S : Finset ℕ) (L : ℕ → Finset ℕ) (F : ℕ → ℕ → ℕ) :
    ∃ n : ℕ, ∀ i ∈ S, ∀ j ∈ L i, F i j ≤ n := by
  refine ⟨S.sup fun i => (L i).sup (F i),fun i hi j hj => ?_⟩
  exact (le_sup (f:=F i) hj).trans (le_sup (f:=fun k => (L k).sup (F k)) hi)

omit [Fact p.Prime] in
theorem reversed_lists (S : Finset ℕ) (L : ℕ → Finset ℕ) (F G : ℕ → ℕ → ℕ)
    (hf : ∀ i ∈ S, Set.InjOn (F i) ↑(L i)) (hg : ∀ i ∈ S, Set.InjOn (G i) ↑(L i))
    (hn : ∀ i ∈ S, budget S.card ≤ (L i).card) :
    ∃ x : ℕ → ℕ, (∀ i ∈ S, x i ∈ L i) ∧
      Reads (fun i => F i (x i)) S ∧ Reads (fun i => G i (x i)) S := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    exact ⟨id,by simp,by simp [Reads],by simp [Reads]⟩
  obtain ⟨r,hr⟩ := order_exists S
  obtain ⟨m₁,h₁⟩ := ceiling S L F
  obtain ⟨m₂,h₂⟩ := ceiling S L G
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (threshold S.card+S.card+m₁+m₂+1)
  let : Fact q.Prime := ⟨hprime⟩
  apply projected (p:=q) L F G hr rfl (card_pos.mpr h) (by omega) (by omega) _ _ hn
  · intro i hi a ha b hb he
    exact hf i hi ha hb (cast_unique ((h₁ i hi a ha).trans_lt (by omega : m₁ < q))
      ((h₁ i hi b hb).trans_lt (by omega : m₁ < q)) he)
  intro i hi a ha b hb he
  exact hg i hi ha hb (cast_unique ((h₂ i hi a ha).trans_lt (by omega : m₂ < q))
    ((h₂ i hi b hb).trans_lt (by omega : m₂ < q)) he)

omit [Fact p.Prime] in
lemma possibilities {f : ℕ → ℕ} {N : ℕ} (h : Reads f S) (hb : ∀ i ∈ S, f i ≤ N) :
    2^S.card ≤ S.card * N + 1 := by
  rw [← card_powerset,← card_range (S.card * N+1)]
  apply card_le_card_of_injOn (fun T => ∑ i ∈ T, f i)
  · intro T ht
    have hh := mem_powerset.mp ht
    apply mem_range.mpr
    have hle : (∑ i ∈ T, f i) ≤ ∑ _ ∈ T, N := sum_le_sum (fun _ hi => hb _ (hh hi))
    simp only [sum_const,smul_eq_mul] at hle
    exact Nat.lt_succ_of_le (hle.trans (Nat.mul_le_mul_right _ (card_le_card hh)))
  intro T ht U hu he
  exact h T (mem_powerset.mp ht) U (mem_powerset.mp hu) he

def need (s : ℕ) : ℕ := min (3^(s-1)) (budget s)

lemma monotone_need {a b : ℕ} (hab : a ≤ b) : need a ≤ need b := by
  unfold need budget mainTerm
  gcongr

/-- Either positive-difference exclusion or the reverse-order projection
can supply the representatives. -/
theorem paired (L : ℕ → Finset ℕ) (rows : ℕ → ℕ)
    (hp : ∀ i ∈ S, ∀ x ∈ L i, 0 < x ∧ x < rows i)
    (hl : ∀ i ∈ S, need S.card ≤ (L i).card) :
    ∃ f g : ℕ → ℕ, (∀ i ∈ S, f i ∈ L i ∧ g i = rows i - f i) ∧ Reads f S ∧ Reads g S := by
  rcases le_total (3^(S.card-1)) (budget S.card) with ht|ht
  · exact select L rows hp fun i hi => by simpa [need, min_eq_left ht] using hl i hi
  have hf (i : ℕ) (_hi : i ∈ S) : Set.InjOn id (↑(L i) : Set ℕ) := fun _ _ _ _ h => h
  have hg (i : ℕ) (hi : i ∈ S) : Set.InjOn (rows i - ·) (↑(L i) : Set ℕ) := by
    intro a ha b hb e
    have ha' := (hp i hi a ha).2
    have hb' := (hp i hi b hb).2
    change rows i - a = rows i - b at e
    omega
  obtain ⟨x,hx,h₁,h₂⟩ := reversed_lists S L (fun _ => id) (fun i j => rows i-j) hf hg
    (fun i hi => by simpa [need,min_eq_right ht] using hl i hi)
  exact ⟨x,fun i => rows i - x i,fun i hi => ⟨hx i hi,rfl⟩,h₁,h₂⟩

end TwoDecoders
end
end
