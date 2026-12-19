module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Finite ingredients in the weighted restriction argument. The exchange theorem is valid
for any family of quadruples. No arithmetic properties of its labels
are needed once the four weighted pair counts have been bounded. -/
@[expose] public section
open Finset
noncomputable section
namespace SiftedFourth

variable {ι ξ : Type} [DecidableEq ι]

/-- A weighted first moment over subsets. For sieve applications l p = log p. -/
lemma subset_moment (P : Finset ι) (g l : ι → ℝ) (hg : ∀ i ∈ P, 0 ≤ g i) :
    ∑ t ∈ P.powerset, (∏ i ∈ t, g i) * (∑ i ∈ t, l i) =
    (∏ i ∈ P, (1 + g i)) * (∑ i ∈ P, g i/(1 + g i)*l i) := by
  induction P using Finset.induction with
  | empty => simp
  | insert a P ha ih =>
    have h0 (t : Finset ι) (ht : t ∈ P.powerset) : a ∉ t :=
      notMem_of_mem_powerset_of_notMem ht ha
    have hd : Disjoint P.powerset (P.powerset.image (insert a)) := by
      apply disjoint_left.mpr
      intro t ht hi
      obtain ⟨s, _, rfl⟩ := mem_image.mp hi
      exact h0 _ ht (mem_insert_self _ _)
    have hi : Set.InjOn (insert a) (P.powerset : Set (Finset ι)) := by
      intro t ht u hu he
      simpa only [erase_insert (h0 t ht),erase_insert (h0 u hu)]
        using congrArg (fun s : Finset ι => s.erase a) he
    have hp : 0 < 1 + g a := by
      have := hg a (mem_insert_self _ _)
      linarith
    specialize ih (fun i h => hg i (mem_insert_of_mem h))
    rw [powerset_insert,sum_union hd,sum_image hi,prod_insert ha,sum_insert ha]
    have hstep (t : Finset ι) (ht : t ∈ P.powerset) :
        (∏ i ∈ insert a t, g i) * (∑ i ∈ insert a t, l i) =
        (g a * l a) * (∏ i ∈ t, g i) + g a * ((∏ i ∈ t, g i) * (∑ i ∈ t, l i)) := by
      rw [prod_insert (h0 t ht),sum_insert (h0 t ht)]
      ring
    rw [sum_congr rfl hstep,sum_add_distrib,← mul_sum,← mul_sum,
      ← prod_one_add,ih]
    field_simp
    ring

/-- Truncate the expansion of a product into subsets at any additive cost L. -/
theorem truncate (P : Finset ι) (g l : ι → ℝ) (L : ℝ)
    (hg : ∀ i ∈ P, 0 ≤ g i) (hl : ∀ i ∈ P, 0 ≤ l i) (hL : 0 < L)
    (h : ∑ i ∈ P, g i/(1 + g i)*l i ≤ L/2) :
    (∏ i ∈ P, (1 + g i)) ≤
      2 * ∑ t ∈ P.powerset with (∑ i ∈ t, l i) ≤ L, ∏ i ∈ t, g i := by
  have hp : 0 ≤ ∏ i ∈ P, (1 + g i) :=
    prod_nonneg (fun i hi => add_nonneg zero_le_one (hg i hi))
  have haux :
      L * (∏ i ∈ P, (1 + g i)) ≤
        L * (∑ t ∈ P.powerset with (∑ i ∈ t, l i) ≤ L, ∏ i ∈ t, g i) +
        (∏ i ∈ P, (1 + g i)) * (∑ i ∈ P, g i/(1 + g i)*l i) := by
    rw [← subset_moment P g l hg,prod_one_add,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    have hsub := mem_powerset.mp ht
    have hg' : 0 ≤ ∏ i ∈ t, g i := prod_nonneg (fun i hi => hg i (hsub hi))
    have hl' : 0 ≤ ∑ i ∈ t, l i := sum_nonneg (fun i hi => hl i (hsub hi))
    split
    · exact le_add_of_nonneg_right (mul_nonneg hg' hl')
    · rename_i hn
      rw [mul_zero,zero_add,mul_comm]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hn) hg'
  apply le_of_mul_le_mul_left _ hL
  linarith only [haux,mul_le_mul_of_nonneg_left h hp]

/-- Combine the progression bounds with pointwise truncation. The scale M
absorbs the absolute implied constant in the arithmetic large sieve. -/
theorem weighted_sieve (P : Finset ι) (A : Finset ξ)
    (g : ι → ξ → ℝ) (l u w : ι → ℝ) (L M : ℝ)
    (hg : ∀ i ∈ P, ∀ x ∈ A, 0 ≤ g i x) (hl : ∀ i ∈ P, 0 ≤ l i)
    (hu : ∀ i ∈ P, 0 ≤ u i) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hL : 0 < L) (hM : 0 ≤ M)
    (hmass : ∀ x ∈ A, ∑ i ∈ P, g i x/(1 + g i x)*l i ≤ L/2)
    (hprog : ∀ t ∈ P.powerset, (∑ i ∈ t, l i) ≤ L →
       (∑ x ∈ A, ∏ i ∈ t, g i x) ≤ M*((∏ i ∈ t, w i) * ∏ i ∈ P \ t, u i)) :
    (∑ x ∈ A, ∏ i ∈ P, (1 + g i x)) ≤ 2*M*∏ i ∈ P, (w i + u i) := by
  let U := P.powerset.filter fun t => (∑ i ∈ t, l i) ≤ L
  calc
    _ ≤ ∑ x ∈ A, 2 * ∑ t ∈ U, ∏ i ∈ t, g i x := by
      apply sum_le_sum
      intro x hx
      exact truncate P (fun i => g i x) l L (fun i hi => hg i hi x hx) hl hL (hmass x hx)
    _ = 2 * ∑ t ∈ U, ∑ x ∈ A, ∏ i ∈ t, g i x := by rw [← mul_sum,sum_comm]
    _ ≤ 2 * ∑ t ∈ U, M*((∏ i ∈ t, w i) * ∏ i ∈ P \ t, u i) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro t ht
      obtain ⟨htP,htL⟩ := mem_filter.mp ht
      exact hprog t htP htL
    _ ≤ 2 * ∑ t ∈ P.powerset, M*((∏ i ∈ t, w i) * ∏ i ∈ P \ t, u i) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro t ht _
      apply mul_nonneg hM
      exact mul_nonneg (prod_nonneg fun i hi => hw i (mem_powerset.mp ht hi))
        (prod_nonneg fun i hi => hu i (mem_sdiff.mp hi).1)
    _ = 2*M*∏ i ∈ P, (w i + u i) := by rw [← mul_sum,← prod_add,mul_assoc]

/-- Bound the total weight of witnesses at any fixed ordered pair. -/
def PairBound (Q : Finset ξ) (a b : ξ → ι) (w : ξ → ℝ) (K : ℝ) : Prop :=
  ∀ x y, (∑ t ∈ Q, if a t = x ∧ b t = y then w t else 0) ≤ K

lemma pair_sum {P : Finset ι} {Q : Finset ξ} {a b : ξ → ι} {w : ξ → ℝ} {K : ℝ}
    (ha : ∀ t ∈ Q, a t ∈ P) (hb : ∀ t ∈ Q, b t ∈ P) (h : PairBound Q a b w K)
    (f : ι → ℝ) :
    (∑ t ∈ Q, w t * f (a t)^2 * f (b t)^2) ≤ K * (∑ x ∈ P, f x^2)^2 := by
  have key (t) (ht : t ∈ Q) :
      w t * f (a t)^2 * f (b t)^2 =
        ∑ x ∈ P, ∑ y ∈ P, (if a t = x ∧ b t = y then w t else 0)*f x^2*f y^2 := by
    rw [sum_eq_single_of_mem (a t) (ha t ht)]
    · simp [ite_mul,hb t ht]
    intro x _ hx
    simp [Ne.symm hx]
  have swap (x) :
      (∑ t ∈ Q, ∑ y ∈ P, (if a t = x ∧ b t = y then w t else 0)*f x^2*f y^2) =
        ∑ y ∈ P, ∑ t ∈ Q, (if a t = x ∧ b t = y then w t else 0)*f x^2*f y^2 :=
    sum_comm
  rw [sum_congr rfl key,sum_comm,sq (∑ x ∈ P, f x^2),sum_mul,mul_sum]
  apply sum_le_sum
  intro x _
  rw [swap,mul_sum,mul_sum]
  apply sum_le_sum
  intro y _
  rw [← sum_mul,← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h x y) (sq_nonneg _))
    (sq_nonneg _)

lemma amgm {x y z t r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (h : r^4 ≤ x*y*z*t) : 4*r ≤ x+y+z+t := by
  have h1 : 4*x*y ≤ (x+y)^2 := by nlinarith [sq_nonneg (x-y)]
  have h2 : 4*z*t ≤ (z+t)^2 := by nlinarith [sq_nonneg (z-t)]
  have h3 : (4*r^2)^2 ≤ ((x+y)*(z+t))^2 := by
    linarith only [h,mul_le_mul h1 h2 (by positivity) (sq_nonneg (x+y))]
  have h4 : 4*r^2 ≤ (x+y)*(z+t) := by
    by_contra! hg
    have hpos : 0 ≤ (x+y)*(z+t) := by positivity
    nlinarith only [h3,hg,hpos]
  have h5 : (4*r)^2 ≤ (x+y+z+t)^2 := by
    linarith only [h4,sq_nonneg (x+y-(z+t))]
  by_contra! hg
  have hpos : 0 ≤ x+y+z+t := by positivity
  nlinarith only [h5,hg,hpos]

lemma four_weights (a b c d u v w z : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (hp : 1 ≤ u*v*w*z) :
    4*(a*b*c*d) ≤ u*a^2*b^2 + v*c^2*d^2 + w*a^2*c^2 + z*b^2*d^2 := by
  apply amgm (by positivity) (by positivity) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ (a*b*c*d)^4 by positivity)]

/-- The weighted four-term inequality used on an additive quadruple. -/
lemma four_term (a b c d z : ℝ) (hz : 0 < z) :
    4*(a*b*c*d) ≤ z*a^2*b^2 + z*c^2*d^2 + z⁻¹*a^2*c^2 + z⁻¹*b^2*d^2 := by
  apply four_weights a b c d z z z⁻¹ z⁻¹ hz hz (inv_pos.mpr hz) (inv_pos.mpr hz)
  field_simp
  exact le_rfl

/-- Weights obtained from multiplying local Perron factors satisfy this test. -/
lemma perron_weights (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let v := (a+b+c+d)/4
    1 ≤ (v/a)*(v/b)*(v/c)*(v/d) := by
  dsimp only
  have h1 : 4*a*b ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : 4*c*d ≤ (c+d)^2 := by nlinarith [sq_nonneg (c-d)]
  have h3 : 4*(a+b)*(c+d) ≤ (a+b+c+d)^2 := by
    linarith only [sq_nonneg (a+b-(c+d))]
  have h4 := mul_le_mul h3 h3 (by positivity) (sq_nonneg _)
  have h5 := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
  field_simp
  linarith only [h4,h5]

/-- The normalization at a fixed ordered pair. The hypotheses give the
eigenvector equation before dividing each completion by 4 v. -/
lemma perron_mean (T : Finset ξ) (p β lam v b : ℝ) (m : ξ → ℝ)
    (hp : 0 < p) (hv : 0 < v) (hb : 0 < b)
    (h : ∑ t ∈ T, m t = 4*p*β^2*lam*v) :
    b*((T.card:ℝ)/p + (∑ t ∈ T, (m t/(4*v)/b - 1))/p) = β^2*lam := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div,← sum_div,h]
  field_simp
  ring

/-- The scalar part of the spectral bound. Here a is the coefficient of
the normalized constant and b is the norm of the orthogonal part. -/
lemma spectral_bound (β D a b x y : ℝ) (hβ : 3/4 ≤ β) (hD : 0 ≤ D)
    (hab : a^2 + b^2 = 1) (hx : x^2 ≤ (D/β^6)*b^2) (hy : y ≤ 8*b^2/9) :
    a^2*(1 + D/β^4) + 2*a*x + y ≤ 1 + 54*D := by
  have hp : 0 < β := by linarith
  have h4 : 1/β^4 ≤ 256/81 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) hβ 4]
  have h6 : 9/β^6 ≤ 4096/81 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) hβ 6]
  have hc : 2*a*x ≤ 9*a^2*(D/β^6) + b^2/9 := by
    by_contra! hn
    have hpos : 0 ≤ 9*a^2*(D/β^6) + b^2/9 := by positivity
    have hs := pow_lt_pow_left₀ hn hpos (by decide : (2:ℕ) ≠ 0)
    nlinarith only [hs, sq_nonneg (9*a^2*(D/β^6) - b^2/9),
      mul_le_mul_of_nonneg_left hx (sq_nonneg a)]
  have hh : 1/β^4 + 9/β^6 ≤ 54 := by linarith only [h4,h6]
  have ha : a^2 ≤ 1 := by linarith only [hab,sq_nonneg b]
  have hk : a^2 * (D/β^4) + 9*a^2*(D/β^6) ≤ 54*D := by
    calc
      _ = (1/β^4 + 9/β^6) * (a^2*D) := by ring
      _ ≤ 54 * (a^2*D) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ ≤ 54*D := by linarith only [mul_le_mul_of_nonneg_right ha hD]
  linarith only [hab,hc,hy,hk]

/-- The four weighted counts may be controlled independently. -/
theorem exchange_general {P : Finset ι} {Q : Finset ξ} {a b c d : ξ → ι}
    {u v w z : ξ → ℝ} {K : ℝ}
    (hP : ∀ t ∈ Q, a t ∈ P ∧ b t ∈ P ∧ c t ∈ P ∧ d t ∈ P)
    (hp : ∀ t ∈ Q, 0 < u t ∧ 0 < v t ∧ 0 < w t ∧ 0 < z t ∧
      1 ≤ u t * v t * w t * z t)
    (hab : PairBound Q a b u K) (hcd : PairBound Q c d v K)
    (hac : PairBound Q a c w K) (hbd : PairBound Q b d z K) (f : ι → ℝ) :
    (∑ t ∈ Q, f (a t)*f (b t)*f (c t)*f (d t)) ≤ K * (∑ x ∈ P, f x^2)^2 := by
  have ha := fun t ht => (hP t ht).1
  have hb := fun t ht => (hP t ht).2.1
  have hc := fun t ht => (hP t ht).2.2.1
  have hd := fun t ht => (hP t ht).2.2.2
  have hu := sum_le_sum fun t ht => four_weights (f (a t)) (f (b t)) (f (c t)) (f (d t))
    (u t) (v t) (w t) (z t) (hp t ht).1 (hp t ht).2.1 (hp t ht).2.2.1
    (hp t ht).2.2.2.1 (hp t ht).2.2.2.2
  simp only [← mul_sum,sum_add_distrib] at hu
  linarith only [hu,pair_sum ha hb hab f,pair_sum hc hd hcd f,pair_sum ha hc hac f,
    pair_sum hb hd hbd f]

/-- Exchange the sum and difference diagonals with reciprocal weights. -/
theorem exchange {P : Finset ι} {Q : Finset ξ} {a b c d : ξ → ι}
    {z : ξ → ℝ} {K : ℝ}
    (hP : ∀ t ∈ Q, a t ∈ P ∧ b t ∈ P ∧ c t ∈ P ∧ d t ∈ P)
    (hz : ∀ t ∈ Q, 0 < z t)
    (hab : PairBound Q a b z K) (hcd : PairBound Q c d z K)
    (hac : PairBound Q a c (fun t => (z t)⁻¹) K)
    (hbd : PairBound Q b d (fun t => (z t)⁻¹) K) (f : ι → ℝ) :
    (∑ t ∈ Q, f (a t)*f (b t)*f (c t)*f (d t)) ≤ K * (∑ x ∈ P, f x^2)^2 := by
  apply exchange_general hP _ hab hcd hac hbd f
  intro t ht
  have hv := hz t ht
  refine ⟨hv,hv,inv_pos.mpr hv,inv_pos.mpr hv,?_⟩
  field_simp
  exact le_rfl

/-- The normalized local factor. Retaining its first term cancels
the quadratic contribution. -/
lemma local_factor (θ u : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/4) (hu : 1-2*θ ≤ u) :
    (1-2*θ)/(1-θ)^2 * (1 + θ^2 / ((1-2*θ)*u)) ≤ 1 + 8*θ^3 := by
  have ha : 0 < 1-2*θ := by linarith
  have hb : 0 < 1-θ := by linarith
  have hc : 0 < u := ha.trans_le hu
  have he : (1-2*θ)/(1-θ)^2 * (1 + θ^2 / ((1-2*θ)*u)) =
      1 + θ^2*(1-u)/((1-θ)^2*u) := by field_simp;ring
  have hs : 1/4 ≤ (1-θ)^2*u := by
    have ht : 1/2 ≤ (1-θ)^2 := by nlinarith
    have hv : 1/2 ≤ u := by linarith
    nlinarith [mul_le_mul ht hv (by norm_num : (0:ℝ) ≤ 1/2) (sq_nonneg _)]
  rw [he,add_le_add_iff_left,div_le_iff₀ (by positivity)]
  have hw := mul_le_mul_of_nonneg_left (show 1-u ≤ 2*θ by linarith) (sq_nonneg θ)
  linarith only [hw,mul_le_mul_of_nonneg_left hs (show 0 ≤ θ^3 by positivity)]

/-- Passing from residue-class sums to ordinary sums loses at most two. -/
lemma from_period (T : Finset ξ) (s : ξ → ℕ) (M : ℕ) (hM : 0 < M)
    (h : ∀ t ∈ T, s t < 2*M) :
    (∑ r ∈ range M, (((T.filter fun t => s t % M = r).card:ℝ)^2)) ≤
      2*∑ n ∈ range (2*M), (((T.filter fun t => s t = n).card:ℝ)^2) := by
  classical
  rw [two_mul M,sum_range_add,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro r hr
  have hl := mem_range.mp hr
  have he :
      (T.filter fun t => s t % M = r) =
      (T.filter fun t => s t = r) ∪ (T.filter fun t => s t = M+r) := by
    ext t
    simp only [mem_filter,mem_union]
    by_cases ht : t ∈ T
    · have hx := h t ht
      simp only [ht,true_and]
      by_cases hi : s t < M
      · rw [Nat.mod_eq_of_lt hi]
        omega
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hi), Nat.mod_eq_of_lt (by omega : s t - M < M)]
      omega
    simp [ht]
  have hd : Disjoint (T.filter fun t => s t = r) (T.filter fun t => s t = M+r) := by
    apply disjoint_left.mpr
    intro t ht ht'
    have := (mem_filter.mp ht).2
    have := (mem_filter.mp ht').2
    omega
  rw [he,card_union_of_disjoint hd,Nat.cast_add]
  nlinarith only [sq_nonneg ((((T.filter fun t => s t = r).card:ℝ)) -
    ((T.filter fun t => s t = M+r).card:ℝ))]

end SiftedFourth
