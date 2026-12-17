module

public import Mathlib

/-!
# Simultaneous splitting of a sequence of matchings
Each row consists of all strict representations of its target inside a finite set.
A single colouring controls both children in every sufficiently late row.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace ThinPrimes

def pool (n : ℕ) := (Ico 3 n).filter Nat.Prime
def stock (M : ℕ) := (Icc 3 M).filter Nat.Prime
def rows (P : Finset ℕ) (m : ℕ) := P.filter fun p => ∃ q ∈ P, p+q=m

section
variable {L : ℕ} {Q : Finset ℕ}
def lefts (Q : Finset ℕ) (m : ℕ) := (rows Q m).filter fun p => p < m-p

def edge (m p : ℕ) : Finset ℕ := {p,m-p}

def hits (Q : Finset ℕ) (D : Fin L → Finset ℕ) (m : ℕ) (i : Fin L) :=
  (lefts Q m).filter fun p => edge m p ⊆ D i

lemma left_spec {m p : ℕ} (hp : p ∈ lefts Q m) :
    p ∈ Q ∧ m-p ∈ Q ∧ p < m-p ∧ p + (m-p) = m := by
  obtain ⟨hr,hlt⟩ := mem_filter.mp hp
  obtain ⟨ha,q,hq,h⟩ := mem_filter.mp hr
  exact ⟨ha,by rwa [show m-p=q by omega],hlt,by omega⟩

lemma size_edge {T : Finset ℕ} {m : ℕ} (ht : T ⊆ lefts Q m) :
    (T.biUnion (edge m)).card = 2*T.card := by
  have hd : (T : Set ℕ).PairwiseDisjoint (edge m) := by
    intro p hp q hq hne
    have hs := left_spec (ht hp)
    have hs' := left_spec (ht hq)
    apply disjoint_left.mpr
    intro x hx hy
    simp only [edge,mem_insert,mem_singleton] at hx hy
    omega
  have he (p : ℕ) (hp : p ∈ T) : (edge m p).card = 2 := by
    simp [edge,(left_spec (ht hp)).2.2.1.ne]
  rw [card_biUnion hd,sum_congr rfl he,sum_const,smul_eq_mul,mul_comm]

lemma lefts_count (Q : Finset ℕ) (m : ℕ) :
    (rows Q m).card / 2 ≤ (lefts Q m).card := by
  have hs : rows Q m ⊆ insert (m/2) ((lefts Q m).biUnion (edge m)) := by
    intro p hp
    obtain ⟨ha,q,hq,h⟩ := mem_filter.mp hp
    by_cases he : p=q
    · exact mem_insert.mpr (Or.inl (by omega))
    apply mem_insert_of_mem
    apply mem_biUnion.mpr
    rcases lt_or_gt_of_ne he with hl|hl
    · exact ⟨p,mem_filter.mpr ⟨hp,by omega⟩,mem_insert_self _ _⟩
    exact ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨hq,p,ha,by omega⟩,by omega⟩,
      mem_insert_of_mem (mem_singleton.mpr (by omega))⟩
  have hh := (card_le_card hs).trans (card_insert_le _ _)
  rw [size_edge (Subset.refl _ : lefts Q m ⊆ lefts Q m)] at hh
  omega

end

section
variable {L : ℕ} {P : Finset ℕ}

def complement (P : Finset ℕ) : (↥P.powerset) ≃ (↥P.powerset) where
  toFun A := ⟨P \ A.val,mem_powerset.mpr sdiff_subset⟩
  invFun A := ⟨P \ A.val,mem_powerset.mpr sdiff_subset⟩
  left_inv A := Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powerset.mp A.property))
  right_inv A := Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powerset.mp A.property))

def Fair (P : Finset ℕ) (D : Fin L → Finset ℕ) : Prop :=
  ∀ S ⊆ P, 2^S.card * (univ.filter fun i => S ⊆ D i).card = L

lemma uniform_fair (e : Fin L ≃ (↥P.powerset)) : Fair P (fun i => (e i).val) := by
  intro S hs
  have hi (i : Fin L) : (e i).val ⊆ P := mem_powerset.mp (e i).property
  have hc : (univ.filter fun i => S ⊆ (e i).val).card = (P \ S).powerset.card := by
    refine card_bij' (fun i _ => (e i).val \ S)
      (fun T ht => e.symm ⟨T ∪ S,mem_powerset.mpr
        (union_subset ((mem_powerset.mp ht).trans sdiff_subset) hs)⟩) ?_ ?_ ?_ ?_
    · intro i _
      exact mem_powerset.mpr (Finset.sdiff_subset_sdiff (hi i) (Subset.refl _))
    · intro T ht
      rw [mem_filter,e.apply_symm_apply]
      exact ⟨mem_univ _,subset_union_right⟩
    · intro i h
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext (Finset.sdiff_union_of_subset (mem_filter.mp h).2)
    intro T ht
    simp only [e.apply_symm_apply]
    have hh := mem_powerset.mp ht
    ext t
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,(mem_sdiff.mp (hh h)).2⟩⟩
  have hh : L=P.powerset.card := by
    simpa using Fintype.card_congr e
  rw [hc,card_powerset,card_sdiff_of_subset hs,← pow_add,Nat.add_sub_of_le (card_le_card hs)]
  simpa only [card_powerset] using hh.symm

end

namespace Family
structure Grid where
  aim : ℕ → ℕ
  base : ℕ → Finset ℕ
  ok : ∀ m, base m ⊆ pool m

variable (Z : Grid)

def inlet (U : Set ℕ) (m : ℕ) := (Z.base m).filter (· ∈ U)
def stockSize (U : Set ℕ) (m : ℕ) := (lefts (inlet Z U m) (Z.aim m)).card
def subCount (U : Set ℕ) (B : Finset ℕ) (m : ℕ) :=
  ((lefts (inlet Z U m) (Z.aim m)).filter fun p => edge (Z.aim m) p ⊆ B).card

variable (U : Set ℕ)

section

variable {L : ℕ} {P Q : Finset ℕ} {D : Fin L → Finset ℕ}

lemma fair_pairs (h : Fair P D) (hs : Q ⊆ P) (m : ℕ) :
    ∀ T ⊆ lefts Q m, 4^T.card * (univ.filter fun i => T ⊆ hits Q D m i).card = L := by
  intro T ht
  have hs' : T.biUnion (edge m) ⊆ P := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    have hm := left_spec (ht hp)
    simp only [edge,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hs hm.1
    · exact hs hm.2.1
  have e : (univ.filter fun i => T ⊆ hits Q D m i) =
      (univ.filter fun i => T.biUnion (edge m) ⊆ D i) := by
    apply filter_congr
    intro i _
    exact ⟨fun a x hx => by
      obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp (a hp)).2 hx,
      fun a p hp => mem_filter.mpr ⟨ht hp,fun x hx => a (mem_biUnion.mpr ⟨p,hp,hx⟩)⟩⟩
  have hh := h _ hs'
  rw [size_edge ht,pow_mul] at hh
  rw [e]
  exact hh

lemma polynomial_expand {R T : Finset ℕ} (h : T ⊆ R) (x : ℝ) :
    x^T.card = ∑ U ∈ R.powerset, if U ⊆ T then (x-1)^U.card else 0 := by
  have he : R.powerset.filter (· ⊆ T) = T.powerset := by
    ext A
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun ht => ⟨ht.trans h,ht⟩⟩
  rw [← sum_filter,he]
  simpa only [sub_add_cancel,prod_const] using prod_add_one (f:=fun _ => x-1) T

theorem generating {M m : ℕ} (h : Fair (stock M) D) (hu : m ≤ M) (x : ℝ) :
    (∑ i, x ^ subCount Z U (D i) m) = (L:ℝ) * ((3+x)/4)^stockSize Z U m := by
  have hs : inlet Z U m ⊆ stock M := by
    intro p hp
    obtain ⟨hl,hp⟩ := mem_filter.mp (Z.ok m (mem_filter.mp hp).1)
    have := mem_Ico.mp hl
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),hp⟩
  let R := lefts (inlet Z U m) (Z.aim m)
  let Y := hits (inlet Z U m) D (Z.aim m)
  have hy (i : Fin L) : Y i ⊆ R := filter_subset _ _
  have hz : ((3+x)/4)^stockSize Z U m = ∑ U ∈ R.powerset, ((x-1)/4)^U.card := by
    rw [show (3+x)/4=(x-1)/4+1 by ring]
    simpa only [prod_const] using! prod_add_one (f:=fun _ => (x-1)/4) R
  change (∑ i, x ^ (Y i).card) = _
  rw [sum_congr rfl (fun i _ => polynomial_expand (hy i) x),sum_comm,hz,mul_sum]
  apply sum_congr rfl
  intro U hU
  have ha : (4:ℝ)^U.card * (univ.filter fun i => U ⊆ Y i).card = L := by
    exact_mod_cast fair_pairs h hs (Z.aim m) U (mem_powerset.mp hU)
  rw [← sum_filter,sum_const,nsmul_eq_mul,← ha,div_pow]
  field_simp

end

section

open Real

lemma exp_quad {x : ℝ} (h : x ≤ 1/2) : exp x ≤ 1+x+2*x^2 := by
  have hh : 0 < 1-x := by linarith
  have hx := add_one_le_exp (-x)
  rw [exp_neg] at hx
  have ht : exp x * (1-x) ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ (exp_pos x),one_div]
    linarith
  apply le_of_mul_le_mul_right _ hh
  nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1-2*x)]

lemma one_trial {t : ℝ} (hl : -(1/6) ≤ t) (hu : t ≤ 1/6) :
    exp (-t)*((3+exp (4*t))/4) ≤ exp (6*t^2) := by
  have he : exp (-t)*exp (4*t) = exp (3*t) := by rw [← exp_add];ring_nf
  linarith only [he,exp_quad (show -t ≤ 1/2 by linarith),
    exp_quad (show 3*t ≤ 1/2 by linarith),add_one_le_exp (6*t^2)]

variable {L M m : ℕ} {D : Fin L → Finset ℕ}

def deviation (m h : ℕ) := 4*(h:ℝ)-(stockSize Z U m:ℝ)

theorem mgf (h : Fair (stock M) D) (hm : m ≤ M) {t : ℝ}
    (hl : -(1/6) ≤ t) (hu : t ≤ 1/6) :
    (∑ i, exp (t*deviation Z U m (subCount Z U (D i) m))) ≤ L*exp (6*t^2*stockSize Z U m) := by
  have hi (i : Fin L) : exp (t*deviation Z U m (subCount Z U (D i) m)) =
      exp (-t)^stockSize Z U m * exp (4*t)^subCount Z U (D i) m := by
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
    unfold deviation
    ring_nf
  rw [sum_congr rfl (fun i _ => hi i),← mul_sum,generating Z U h hm,
    mul_left_comm,← mul_pow,mul_comm (6*t^2),exp_nat_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (one_trial hl hu) _) (by positivity)

lemma mark {P : Fin L → Prop} {w : Fin L → ℝ} {A B : ℝ} (hp : 0 < A)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, P i → A ≤ w i)
    (hu : ∑ i, w i ≤ B) :
    ((univ.filter P).card : ℝ) ≤ B/A := by
  rw [le_div_iff₀ hp,← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun i hi => h i (mem_filter.mp hi).2)).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hw i)).trans hu)

def rate (j : ℕ) := ((2:ℝ)/5)^j

lemma exposure {a d : ℝ} {j : ℕ} {s : ℝ}
    (h : Fair (stock M) D) (hm : m ≤ M) (ha : 0 ≤ a) (ha' : a ≤ 1/6)
    (hs : s = 1 ∨ s = -1) (hb : 6*a^2*stockSize Z U m - a*d ≤ -(4/3)*(j:ℝ)) :
    ((univ.filter fun i => d < s*deviation Z U m (subCount Z U (D i) m)).card:ℝ) ≤ L*rate j := by
  have hi : -(1/6) ≤ a*s ∧ a*s ≤ 1/6 := by rcases hs with rfl|rfl <;> constructor <;> linarith
  apply le_trans (mark (exp_pos (a*d)) (fun i => (exp_pos _).le) ?_ (mgf Z U h hm hi.1 hi.2))
  · have hs' : (a*s)^2 = a^2 := by rcases hs with rfl|rfl <;> ring
    rw [mul_div_assoc,← exp_sub,hs']
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
    apply (exp_le_exp.mpr hb).trans
    rw [mul_comm,exp_nat_mul]
    apply pow_le_pow_left₀ (exp_pos _).le _ _
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by norm_num),
      show (4:ℝ)/3=2/3+2/3 by norm_num,exp_add]
    nlinarith [add_one_le_exp (2/3)]
  intro i hh
  apply exp_le_exp.mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh.le ha

end

section

open Real
variable {L M m : ℕ} {D : Fin L → Finset ℕ}
def low (B : Finset ℕ) (m : ℕ) :=
  20*Nat.log 2 m ≤ stockSize Z U m ∧ 8*subCount Z U B m < stockSize Z U m

lemma few_low (h : Fair (stock M) D) (hm : m ≤ M) :
    ((univ.filter fun i => low Z U (D i) m).card:ℝ) ≤ L * rate (Nat.log 2 m) := by
  by_cases ht : 20*Nat.log 2 m ≤ stockSize Z U m
  · have hh (i : Fin L) (hi : low Z U (D i) m) :
        (11/12:ℝ)^stockSize Z U m ≤ (1/2:ℝ)^subCount Z U (D i) m := by
      apply le_trans (pow_le_pow_of_le_one (by norm_num : 0 ≤ (11/12:ℝ))
        (by norm_num) hi.2.le)
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    apply le_trans (mark (by positivity) (fun i => by positivity) hh (generating Z U h hm (1/2)).le)
    rw [mul_div_assoc,← div_pow]
    have he : (3+(1:ℝ)/2)/4/(11/12) = 21/22 := by norm_num
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
    apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 21/22) (by norm_num) ht).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have he : (univ.filter fun i => low Z U (D i) m) = ∅ := by
    ext i
    simp [low,ht]
  rw [he,card_empty,Nat.cast_zero,rate]
  positivity

def width (m : ℕ) : ℝ := √(36 * (stockSize Z U m:ℝ) * Nat.log 2 m)
def side (s : ℝ) (B : Finset ℕ) (m : ℕ) := width Z U m < s*deviation Z U m (subCount Z U B m)

lemma few_side (h : Fair (stock M) D) (hm : m ≤ M) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ((univ.filter fun i => side Z U s (D i) m).card:ℝ) ≤ L * rate (Nat.log 2 m) := by
  have hd : 0 ≤ width Z U m := sqrt_nonneg _
  by_cases hu : width Z U m < 3*stockSize Z U m
  · have hr : 0 < (stockSize Z U m:ℝ) := by linarith
    let a : ℝ := width Z U m / (18*stockSize Z U m)
    have ha : 0 ≤ a := by unfold a;positivity
    have hb : a ≤ 1/6 := by
      rw [show a=width Z U m/(18*stockSize Z U m) by rfl,div_le_iff₀ (by positivity)]
      linarith
    apply exposure Z U (d:=width Z U m) (s:=s) h hm ha hb hs
    have hh : (width Z U m)^2=36*(stockSize Z U m:ℝ)*Nat.log 2 m := sq_sqrt (by positivity)
    apply le_of_eq
    unfold a
    field_simp
    linarith only [hh]
  have he : (univ.filter fun i => side Z U s (D i) m) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hl : (subCount Z U (D i) m:ℝ) ≤ stockSize Z U m := Nat.cast_le.mpr (card_filter_le _ _)
    have hh := (mem_filter.mp hi).2
    unfold side deviation at hh
    rcases hs with rfl|rfl <;> linarith [Nat.cast_nonneg (α:=ℝ) (subCount Z U (D i) m)]
  rw [he,card_empty,Nat.cast_zero,rate]
  positivity

def Safe (B : Finset ℕ) (m : ℕ) :=
  (20*Nat.log 2 m ≤ stockSize Z U m → stockSize Z U m ≤ 8*subCount Z U B m) ∧
  (deviation Z U m (subCount Z U B m))^2 ≤ 36*(stockSize Z U m:ℝ)*Nat.log 2 m

lemma one_failure (h : Fair (stock M) D) (hm : m ≤ M) :
    ((univ.filter fun i => ¬Safe Z U (D i) m).card:ℝ) ≤ 3*L*rate (Nat.log 2 m) := by
  let lowSet := univ.filter fun i => low Z U (D i) m
  let V := univ.filter fun i => side Z U 1 (D i) m
  let W := univ.filter fun i => side Z U (-1) (D i) m
  have hs : (univ.filter fun i => ¬Safe Z U (D i) m) ⊆ lowSet ∪ (V ∪ W) := by
    intro i hi
    by_contra hn
    apply (mem_filter.mp hi).2
    have hu : ¬low Z U (D i) m := fun h => hn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hv : ¬side Z U 1 (D i) m := fun h => hn (mem_union_right _
      (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
    have hw : ¬side Z U (-1) (D i) m := fun h => hn (mem_union_right _
      (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
    refine ⟨fun h => le_of_not_gt (fun ht => hu ⟨h,ht⟩),?_⟩
    unfold side at hv hw
    have hh : (width Z U m)^2=36*(stockSize Z U m:ℝ)*Nat.log 2 m := sq_sqrt (by positivity)
    have ha : |deviation Z U m (subCount Z U (D i) m)| ≤ width Z U m := abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith only [sq_le_sq.mpr (ha.trans (le_abs_self _)),hh]
  have hh := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  apply (Nat.cast_le.mpr hh).trans
  rw [Nat.cast_add,Nat.cast_add]
  apply le_trans (add_le_add (few_low Z U h hm) (add_le_add
    (few_side Z U h hm (Or.inl rfl)) (few_side Z U h hm (Or.inr rfl))))
  exact le_of_eq (by ring)

end

section

lemma middle_rate (k : ℕ) :
    ∑ m ∈ Ico (2^k) (2^(k+1)), rate (Nat.log 2 m) = ((4:ℝ)/5)^k := by
  have hi : (Ico (2^k) (2^(k+1))).card = 2^k := by rw [Nat.card_Ico,pow_succ];omega
  have ha (m : ℕ) (hm : m ∈ Ico (2^k) (2^(k+1))) :
      rate (Nat.log 2 m) = rate k := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    rw [Nat.log_eq_of_pow_le_of_lt_pow hl hu]
  rw [sum_congr rfl ha,sum_const,hi,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,rate,← mul_pow]
  norm_num

lemma total_rate (M k : ℕ) :
    ∑ m ∈ Ico (2^k) M, rate (Nat.log 2 m) ≤ 5*((4:ℝ)/5)^k := by
  by_cases ht : M ≤ 2^(k+1)
  · apply le_trans (b:=∑ m ∈ Ico (2^k) (2^(k+1)), rate (Nat.log 2 m))
    · apply sum_le_sum_of_subset_of_nonneg
      · exact Ico_subset_Ico le_rfl ht
      intro i _ _
      unfold rate
      positivity
    rw [middle_rate]
    linarith [show 0 < ((4:ℝ)/5)^k by positivity]
  have h₁ : 2^k ≤ (2:ℕ)^(k+1) := by rw [pow_succ];omega
  have hh := total_rate M (k+1)
  rw [← sum_Ico_consecutive (f:=fun m => rate (Nat.log 2 m)) h₁ (not_le.mp ht).le,middle_rate]
  rw [pow_succ (4/5:ℝ)] at hh
  linarith only [hh]
termination_by M-2^k
decreasing_by
  have hh : 0 < (2:ℕ)^k := by positivity
  rw [pow_succ] at ht ⊢
  omega

def risky {L : ℕ} (D : Fin L → Finset ℕ) (M : ℕ) :=
  univ.filter fun i => ∃ m ∈ Ico (2^16) (M+1), ¬Safe Z U (D i) m

lemma mem_bad {L M : ℕ} {D : Fin L → Finset ℕ} {i : Fin L} :
    i ∈ risky Z U D M ↔ ∃ m ∈ Ico (2^16) (M+1), ¬Safe Z U (D i) m := by
  simp only [risky,mem_filter,mem_univ,true_and]

lemma group_failures {L : ℕ} (D : Fin L → Finset ℕ) (S : Finset ℕ)
    {A : Finset (Fin L)} (he : ∀ i ∈ A, ∃ m ∈ S, ¬Safe Z U (D i) m) :
    A.card ≤ ∑ m ∈ S, (univ.filter fun i => ¬Safe Z U (D i) m).card := by
  let F := fun m => univ.filter fun i => ¬Safe Z U (D i) m
  have hs : A ⊆ S.biUnion F := by
    intro i hi
    obtain ⟨m,hm,h₂⟩ := he i hi
    exact mem_biUnion.mpr ⟨m,hm,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩
  exact (card_le_card hs).trans card_biUnion_le

theorem simultaneous {L M : ℕ} {D : Fin L → Finset ℕ}
    (h : Fair (stock M) D) :
    7*(risky Z U D M).card ≤ 3*L := by
  have hs := group_failures Z U D (Ico (2^16) (M+1)) (A:=risky Z U D M)
    (fun _ hi => (mem_bad Z U).mp hi)
  have hx : ((risky Z U D M).card:ℝ) ≤ 3*L*(5*((4:ℝ)/5)^16) := by
    apply (Nat.cast_le.mpr hs).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (total_rate (M+1) 16) (by positivity))
    rw [mul_sum,Nat.cast_sum]
    apply sum_le_sum
    intro m hm
    have := mem_Ico.mp hm
    exact one_failure Z U h (by omega)
  have ht : 7*((risky Z U D M).card:ℝ) ≤ 3*L := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  exact_mod_cast ht

end

section

theorem both_prefix (M : ℕ) :
    ∃ A ⊆ stock M, ∀ m : ℕ, 65536 ≤ m → m ≤ M →
      Safe Z U A m ∧ Safe Z U (stock M \ A) m := by
  let L := Fintype.card (↥(stock M).powerset)
  let e := (Fintype.equivFin (↥(stock M).powerset)).symm
  let D : Fin L → Finset ℕ := fun i => (e i).val
  let D' : Fin L → Finset ℕ := fun i => stock M \ D i
  have hp : 0 < L := by simp [L,card_powerset]
  have hm : Fair (stock M) D' := uniform_fair (e.trans (complement _))
  let F := risky Z U D M
  let G := risky Z U D' M
  have ha : 7*F.card ≤ 3*L := simultaneous Z U (uniform_fair e)
  have hb : 7*G.card ≤ 3*L := simultaneous Z U hm
  have hu : (F ∪ G).card < (univ : Finset (Fin L)).card := by
    apply lt_of_le_of_lt (card_union_le _ _)
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hu
  refine ⟨D i,mem_powerset.mp (e i).property,?_⟩
  intro m hl hh
  have hx : m ∈ Ico (2^16) (M+1) := mem_Ico.mpr ⟨hl,by omega⟩
  constructor
  · exact of_not_not (fun h => hi (mem_union_left _ ((mem_bad Z U).mpr ⟨m,hx,h⟩)))
  exact of_not_not (fun h => hi (mem_union_right _ ((mem_bad Z U).mpr ⟨m,hx,h⟩)))

def take (b : ℕ → Bool) (a : Bool) (m : ℕ) :=
  (Z.base m).filter fun p => b p = a

lemma local_count {B C : Finset ℕ} {m : ℕ}
    (h : ∀ p ∈ Z.base m, p ∈ B ↔ p ∈ C) : subCount Z U B m = subCount Z U C m := by
  apply congrArg Finset.card
  apply filter_congr
  intro p hp
  have hh := left_spec hp
  simp only [edge,insert_subset_iff,singleton_subset_iff,h p (mem_filter.mp hh.1).1,h _ (mem_filter.mp hh.2.1).1]

lemma local_transfer {B C : Finset ℕ} {m : ℕ}
    (h : ∀ p ∈ Z.base m, p ∈ B ↔ p ∈ C) (hc : Safe Z U B m) : Safe Z U C m := by
  rw [Safe,← local_count Z U h]
  exact hc

def clause (m : ℕ) : Set (ℕ → Bool) := {b | 65536 ≤ m →
    ∀ a, Safe Z U (take Z b a m) m}

lemma closed_clause (m : ℕ) : IsClosed (clause Z U m) := by
  let proj := fun b : ℕ → Bool => fun i : Fin m => b i.val
  let lift := fun t : Fin m → Bool => fun i : ℕ =>
    if h : i < m then t ⟨i,h⟩ else false
  have hp : Continuous proj := continuous_pi (fun i => continuous_apply i.val)
  have he : clause Z U m = proj ⁻¹' {t | lift t ∈ clause Z U m} := by
    ext b
    have he' (a : Bool) : take Z (lift (proj b)) a m = take Z b a m := by
      apply filter_congr
      intro p hp
      simp only [lift,proj,dite_eq_left (mem_Ico.mp (mem_filter.mp (Z.ok m hp)).1).2]
    simp only [clause,Set.mem_preimage,Set.mem_ofPred_eq,he']
  rw [he]
  exact (isClosed_discrete _).preimage hp

theorem simultaneous_coloring : ∃ b : ℕ → Bool,
    ∀ m : ℕ, 65536 ≤ m → ∀ a, Safe Z U (take Z b a m) m := by
  have hf (S : Finset ℕ) : (⋂ m ∈ S, clause Z U m).Nonempty := by
    let M := S.sup id
    obtain ⟨A,_,hA⟩ := both_prefix Z U M
    let b := fun p => decide (p ∈ A)
    refine ⟨b,Set.mem_iInter₂.mpr ?_⟩
    intro m hm h a
    have hu : m ≤ M := le_sup (f:=id) hm
    have hx (p : ℕ) (hp : p ∈ Z.base m) : p ∈ stock M := by
      obtain ⟨hi,hpr⟩ := mem_filter.mp (Z.ok m hp)
      have := mem_Ico.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),hpr⟩
    cases a
    · refine local_transfer Z U ?_ (hA m h hu).2
      intro p hp
      simp [take,b,hx p hp,hp]
    refine local_transfer Z U ?_ (hA m h hu).1
    intro p hp
    simp [take,b,hp]
  obtain ⟨b,hb⟩ := CompactSpace.iInter_nonempty (closed_clause Z U) hf
  exact ⟨b,fun m => Set.mem_iInter.mp hb m⟩

end

end Family

open Real

lemma sqrt_step {r s k : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hk : 0 ≤ k)
    (he : (4*s-r)^2 ≤ 36*r*k) :
    |2*√s - √r| ≤ 6*√k := by
  rcases hr.eq_or_lt with h|h
  · subst r
    have : s=0 := by nlinarith
    rw [this,sqrt_zero,mul_zero,sub_zero,abs_zero]
    positivity
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr h)
  apply le_trans (b:=|2*√s - √r| * |2*√s + √r|)
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact le_trans (by have := sqrt_nonneg s;linarith) (le_abs_self _)
  rw [← abs_mul,show (2*√s - √r)*(2*√s + √r) = 4*s-r by
    nlinarith [sq_sqrt hr,sq_sqrt hs]]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt hk,sq_sqrt hr]
  linarith

variable (V : Set ℕ)

namespace Family

variable (Z : Grid)

def tint (U : Set ℕ) := (simultaneous_coloring Z U).choose
def child (U : Set ℕ) (a : Bool) := {p ∈ U | tint Z U p = a}

variable (V : Set ℕ)

def node : ℕ → ℕ → Set ℕ
  | 0, _ => V
  | d+1, i => child Z (node d (i/2)) (decide (i%2=1))

def amount (d i m : ℕ) := stockSize Z (node Z V d i) m

lemma partition (d p : ℕ) (hp₀ : p ∈ V) : ∃! i : ℕ, i < 2^d ∧ p ∈ node Z V d i := by
  induction d with
  | zero =>
    refine ⟨0,⟨by decide,hp₀⟩,?_⟩
    intro i hi
    omega
  | succ d ih =>
    obtain ⟨j,⟨hj,hp⟩,huniq⟩ := ih
    let a := tint Z (node Z V d j) p
    refine ⟨2*j+a.toNat,?_,?_⟩
    · change 2*j+a.toNat < 2^(d+1) ∧ p ∈ node Z V (d+1) (2*j+a.toNat)
      rw [pow_succ,node]
      have ht : a.toNat ≤ 1 := by cases a <;> decide
      rw [show (2*j+a.toNat)/2=j by omega]
      refine ⟨by omega,hp,?_⟩
      change a = decide ((2*j+a.toNat)%2=1)
      cases a <;> simp
    intro i hi
    rw [pow_succ,node] at hi
    obtain ⟨hi,hp',ha⟩ := hi
    have he := huniq (i/2) ⟨by omega,hp'⟩
    rw [he] at ha
    change a = _ at ha
    rw [ha]
    by_cases h : i%2=1 <;> simp [h] <;> omega

lemma child_card (U : Set ℕ) (a : Bool) (m : ℕ) :
    stockSize Z (child Z U a) m = subCount Z U (take Z (tint Z U) a m) m := by
  unfold stockSize subCount
  apply congrArg Finset.card
  ext p
  constructor
  · intro hp
    obtain ⟨ha,hb,hl,he⟩ := left_spec hp
    obtain ⟨ha,h₁,h₂⟩ := mem_filter.mp ha
    obtain ⟨hb,h₃,h₄⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨ha,h₁⟩,Z.aim m-p,mem_filter.mpr ⟨hb,h₃⟩,he⟩,hl⟩,?_⟩
    rw [edge,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨ha,h₂⟩,mem_filter.mpr ⟨hb,h₄⟩⟩
  intro hp
  obtain ⟨hl,hd⟩ := mem_filter.mp hp
  obtain ⟨ha,hb,ht,he⟩ := left_spec hl
  rw [edge,insert_subset_iff,singleton_subset_iff] at hd
  have hh (p : ℕ) (h : p ∈ inlet Z U m) (h' : p ∈ take Z (tint Z U) a m) :
      p ∈ inlet Z (child Z U a) m :=
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2,(mem_filter.mp h').2⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh _ ha hd.1,Z.aim m-p,hh _ hb hd.2,he⟩,ht⟩

theorem split_rule (d i : ℕ) {m : ℕ} (hm : 65536 ≤ m) :
    let r := amount Z V d (i/2) m
    let s := amount Z V (d+1) i m
    (20*Nat.log 2 m ≤ r → r ≤ 8*s) ∧
      (4*(s:ℝ)-r)^2 ≤ 36*(r:ℝ)*Nat.log 2 m := by
  simp only [amount,node,child_card]
  exact (simultaneous_coloring Z (node Z V d (i/2))).choose_spec m hm _

theorem discrepancy (d i : ℕ) {m : ℕ} (hm : 65536 ≤ m) :
    |(2:ℝ)^d * √(amount Z V d i m:ℝ) - √(stockSize Z V m:ℝ)| ≤
      6*(2^d-1)*√(Nat.log 2 m:ℝ) := by
  induction d generalizing i with
  | zero => simp [amount,node]
  | succ d ih =>
    have ht := sqrt_step (by positivity) (by positivity) (by positivity) (split_rule Z V d i hm).2
    let a := √(amount Z V (d+1) i m:ℝ)
    let b := √(amount Z V d (i/2) m:ℝ)
    let c := √(stockSize Z V m:ℝ)
    have h₁ : |(2:ℝ)^d*(2*a-b)| ≤ 2^d*(6*√(Nat.log 2 m:ℝ)) := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^d)]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    have h₂ : |(2:ℝ)^d*b-c| ≤ 6*(2^d-1)*√(Nat.log 2 m:ℝ) := ih (i/2)
    change |(2:ℝ)^(d+1)*a-c| ≤ _
    rw [pow_succ,show (2:ℝ)^d*2*a-c=2^d*(2*a-b)+(2^d*b-c) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem all_classes {d m : ℕ} (hm : 65536 ≤ m)
    (h : 144*4^d*Nat.log 2 m ≤ stockSize Z V m) (i : ℕ) :
    stockSize Z V m ≤ 4*4^d * amount Z V d i m ∧
      4*4^d * amount Z V d i m ≤ 9*stockSize Z V m := by
  have ht : (144:ℝ)*4^d*Nat.log 2 m ≤ stockSize Z V m := by exact_mod_cast h
  have hp : ((2:ℝ)^d)^2 = 4^d := by rw [← pow_mul,mul_comm,pow_mul];norm_num
  have hx : 12*(2:ℝ)^d * √(Nat.log 2 m:ℝ) ≤ √(stockSize Z V m:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,hp,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    norm_num; exact ht
  have hh := abs_le.mp (discrepancy Z V d i hm)
  have hn := sqrt_nonneg (Nat.log 2 m:ℝ)
  have h₁ : √(stockSize Z V m:ℝ) ≤ 2*2^d*√(amount Z V d i m:ℝ) := by linarith
  have h₂ : 2*(2:ℝ)^d*√(amount Z V d i m:ℝ) ≤ 3*√(stockSize Z V m:ℝ) := by linarith
  have ha := pow_le_pow_left₀ (by positivity) h₁ 2
  have hb := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow,mul_pow,hp,sq_sqrt (by positivity),sq_sqrt (by positivity)] at ha
  rw [mul_pow,mul_pow,mul_pow,hp,sq_sqrt (by positivity),sq_sqrt (by positivity)] at hb
  norm_num at ha hb
  exact_mod_cast And.intro ha hb

end Family
end ThinPrimes
