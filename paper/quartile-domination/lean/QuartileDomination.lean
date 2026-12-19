import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inequalities for the degree multiplicity bound

The statements below concern finite weighted sums, the exceptional score,
the affine estimate for that score and the final numerical implication.
No probability measure, graph construction or numerical grid is assumed
to be formalized by this file. -/

open Finset
namespace QuartileDomination

section PositiveLayers

variable {ι : Type*} (I : Finset ι) (p f g : ι → ℝ)

/-- On the positive layers, conditional means and success probabilities
are ordered in the same direction. We assume this order and that the
weights are the conditional layer probabilities. -/
theorem positive_layers (hp : ∀ i ∈ I, 0 ≤ p i)
    (hs : ∑ i ∈ I, p i = 1)
    (hfg : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ (f i - f j) * (g i - g j)) :
    (∑ i ∈ I, p i * f i) * (∑ i ∈ I, p i * g i) ≤
      ∑ i ∈ I, p i * (f i * g i) := by
  have h : 0 ≤ ∑ i ∈ I, p i * (∑ j ∈ I, p j * ((f i - f j) * (g i - g j))) :=
    sum_nonneg fun i hi => mul_nonneg (hp i hi)
      (sum_nonneg fun j hj => mul_nonneg (hp j hj) (hfg i hi j hj))
  have inner (i : ι) :
      (∑ j ∈ I, p j * ((f i - f j) * (g i - g j))) =
        f i * g i - f i * (∑ j ∈ I, p j * g j) -
        g i * (∑ j ∈ I, p j * f j) + ∑ j ∈ I, p j * (f j * g j) := by
    calc
      _ = ∑ j ∈ I, (p j * (f i * g i) - f i * (p j * g j) -
          g i * (p j * f j) + p j * (f j * g j)) :=
        sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
          ← sum_mul, ← mul_sum, ← mul_sum, hs, one_mul]
  have outer :
      (∑ i ∈ I, p i * (∑ j ∈ I, p j * ((f i - f j) * (g i - g j)))) =
      (∑ i ∈ I, p i * (f i * g i)) -
      (∑ i ∈ I, p i * f i) * (∑ j ∈ I, p j * g j) -
      (∑ i ∈ I, p i * g i) * (∑ j ∈ I, p j * f j) +
      (∑ j ∈ I, p j * (f j * g j)) := by
    calc
      _ = ∑ i ∈ I, (p i * (f i * g i) -
          p i * f i * (∑ j ∈ I, p j * g j) -
          p i * g i * (∑ j ∈ I, p j * f j) +
          p i * (∑ j ∈ I, p j * (f j * g j))) := by
        apply sum_congr rfl
        intro i _
        rw [inner]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul,
          ← sum_mul, ← sum_mul, hs, one_mul]
  rw [outer] at h
  linarith only [h]

end PositiveLayers

/-- A is the mean of the other test indicators. A₀ is the conditional
mean on the layer with no selected label. The mass of this layer is r. -/
theorem exceptional_layer {r c w A A₀ J : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ A₀) (hle : A₀ ≤ A)
    (hJ : c * A + (w - c) * r * A₀ ≤ J) :
    (c * (1 - r) + r * min w c) * A ≤ J := by
  rcases le_total w c with hw | hw
  · rw [min_eq_left hw]
    have hc := mul_le_mul_of_nonpos_left hle
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) hr)
    linarith only [hc, hJ]
  · rw [min_eq_right hw]
    have hc := mul_nonneg (mul_nonneg (sub_nonneg.mpr hw) hr) ha
    linarith only [hc, hJ]

/-- Weighted averaging over the label of the designated vertex. -/
theorem centre {t c early late J : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : c ≤ 1) (ho : late ≤ early)
    (hj : t * early + (1-t) * c * late ≤ J) :
    (t + (1-t)*c) * (t*early + (1-t)*late) ≤ J := by
  have h := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
    (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ho))
  linarith only [h,hj]

/-- Affine bound for the logarithmic cost X and the sum V of gains. -/
theorem affine {U h β X V : ℝ} (hh : h < 1)
    (hβ : h * (h + U + β) ≤ β) (hV : V ≤ h * X) :
    Real.exp (-U) * (1 + U - X + V) ≤ Real.exp (β - X) := by
  let y := (U+h)/(1-h)
  have hy : 0 < 1-h := sub_pos.mpr hh
  have hye : (1-h)*y = U+h := mul_div_cancel₀ _ hy.ne'
  have hsmall : 1-h ≤ Real.exp (β+U-y) := by
    have hl : y ≤ β+U+h := by
      apply le_of_mul_le_mul_left _ hy
      rw [hye]
      linarith only [hβ]
    linarith only [hl,Real.add_one_le_exp (β+U-y)]
  have hline : 1+U-X+V ≤ (1-h)*(y-X+1) := by
    linarith only [hye,hV]
  calc
    _ ≤ Real.exp (-U) * (Real.exp (β+U-y) * Real.exp (y-X)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact hline.trans ((mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp (y-X)) hy.le).trans
        (mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le))
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- The quartile implication given the degree count and the certified
linear estimate scaled by 10^8. All four variables and γ are natural. -/
theorem quartile {n m a q γ : ℕ} (hm : 2 ≤ m) (hq : 17 ≤ q)
    (hn : n ≤ 4 * (a + (q-2)*m))
    (hγ : 100000000 * γ ≤ 100000000 * a + 17541144 * n + 646792824 * m) :
    γ + 1 ≤ m * (q+a) := by
  have hqm : (q-2)*m + 2*m = m*q := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ q), Nat.mul_comm]
  have hqa : 17*m ≤ m*q := by
    rw [Nat.mul_comm m q]
    exact Nat.mul_le_mul_right m hq
  have hma := Nat.mul_le_mul_right a hm
  rw [Nat.mul_add]
  omega

end QuartileDomination
