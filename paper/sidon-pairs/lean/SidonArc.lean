import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A conditional variance estimate for projected lists

U denotes reciprocal arc lengths. For a pair of entries with
reduced height H write e = 1/H. Relative to the product of the
one-entry probabilities, a joint hit costs at most ∏ (1 + Uᵢ e).
The estimates below take this circle bound as an input. -/

open Finset
open scoped Classical
noncomputable section
namespace SidonArc

variable {ι Ω : Type*} {I : Finset ι} {D : Finset Ω} {U : ι → ℝ}
variable {e : ℝ}

lemma excess (hu : ∀ i ∈ I, 1 ≤ U i) (he : 0 ≤ e) (he' : e ≤ 1) :
    let P := (3:ℝ)^I.card * ∏ i ∈ I, U i
    let S := ∑ i ∈ I, U i
    1 ≤ P ∧ S ≤ P ∧
      ∏ i ∈ I, (1+U i*e) ≤ 1 + S*e + P*e^2 := by
  induction I using Finset.induction_on with
  | empty => simp [sq_nonneg]
  | @insert i I hi ih =>
    have hx := hu i (mem_insert_self _ _)
    obtain ⟨hp,hs,h⟩ := ih (fun j hj => hu j (mem_insert_of_mem hj))
    dsimp only
    rw [card_insert_of_notMem hi,prod_insert hi,prod_insert hi,sum_insert hi,pow_succ]
    let P := (3:ℝ)^I.card * ∏ j ∈ I, U j
    change 1 ≤ P at hp
    change ∑ j ∈ I, U j ≤ P at hs
    have hpx : P ≤ U i * P := le_mul_of_one_le_left (by linarith) hx
    have hxp : U i ≤ U i * P := le_mul_of_one_le_right (by linarith) hp
    rw [show 3^I.card * 3 * (U i * ∏ j ∈ I, U j) = 3 * (U i * P) by unfold P;ring]
    refine ⟨by linarith,by linarith,?_⟩
    apply le_trans (mul_le_mul_of_nonneg_left h
      (add_nonneg zero_le_one (mul_nonneg (zero_le_one.trans hx) he)))
    have hk : P + U i * (∑ j ∈ I, U j) + U i * P * e ≤ 3 * (U i * P) := by
      have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ U i by linarith)
      have h₂ := mul_le_mul_of_nonneg_left he' (show 0 ≤ U i * P by linarith)
      linarith
    change (1+U i*e) * (1 + (∑ j ∈ I, U j)*e + P*e^2) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg e)]

/-- For each positive height h at most C h points contribute.
The threshold A can be taken of order the square root of the list size. -/
theorem layer_sum (w : Ω → ℕ) (v : Ω → ℝ) (A : ℕ) (B : ℕ → ℝ)
    (z : ℝ) (hw : ∀ y ∈ D, 0 < w y)
    (ht : ∀ y ∈ D, A < w y → v y ≤ z) (hz : 0 ≤ z)
    (hl : ∀ h ∈ Icc 1 A, ∑ y ∈ D with w y = h, v y ≤ B h) :
    ∑ y ∈ D, v y ≤ D.card * z + ∑ h ∈ Icc 1 A, B h := by
  let F (h : ℕ) (y : Ω) := if w y = h then v y else 0
  calc
    ∑ y ∈ D, v y ≤ ∑ y ∈ D, (z + ∑ h ∈ Icc 1 A, F h y) := by
      refine sum_le_sum fun y hy => ?_
      by_cases h : w y ≤ A
      · have hh : w y ∈ Icc 1 A := mem_Icc.mpr ⟨hw y hy,h⟩
        simp [F,hh,hz]
      · have hh : w y ∉ Icc 1 A := fun hh => h (mem_Icc.mp hh).2
        simpa [F,hh,h] using ht y hy (Nat.lt_of_not_le h)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
      refine add_le_add le_rfl (sum_le_sum fun h hh => ?_)
      simpa only [F,← sum_filter] using hl h hh


/-- Two sums needed for the relative variance. Includes the diagonal,
which has reduced height one. -/
theorem layers (w : Ω → ℕ) (A : ℕ) (hA : 0 < A)
    (hw : ∀ y ∈ D, 0 < w y)
    (hh : ∀ h ∈ Icc 1 A, (D.filter (fun y => w y = h)).card ≤ 8 * h) :
    (∑ y ∈ D, 1 / (w y : ℝ)) ≤ D.card * (1/(A : ℝ)) + ∑ _h ∈ Icc 1 A, (8 : ℝ) ∧
    (∑ y ∈ D, (1 / (w y : ℝ))^2) ≤
      D.card * (1 / (A : ℝ))^2 + ∑ h ∈ Icc 1 A, (8 : ℝ)/h := by
  have hmono (y) (hy : A < w y) : 1 / (w y : ℝ) ≤ 1 / (A : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hy.le)
  have hb (h) (h₁ : h ∈ Icc 1 A) :
      (↑(D.filter (fun y => w y = h)).card : ℝ) * (1/h : ℝ) ≤ 8 := by
    have hp : (0:ℝ) < h := by exact_mod_cast (mem_Icc.mp h₁).1
    rw [←mul_div_assoc,mul_one,div_le_iff₀ hp]
    exact_mod_cast hh h h₁
  constructor
  · refine layer_sum w (fun y => 1 / (w y : ℝ)) A (fun _ => 8) _ hw
      (fun y _ => hmono y) (by positivity) ?_
    intro h hl
    calc
      _ = ∑ _y ∈ D with w _y = h, (1/h : ℝ) :=
        sum_congr rfl fun _ hy => by rw [(mem_filter.mp hy).2]
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul];exact hb h hl
  · refine layer_sum w (fun y => (1 / (w y : ℝ))^2) A (fun h => 8/(h:ℝ)) _ hw
      (fun y _ hy => pow_le_pow_left₀ (by positivity) (hmono y hy) 2) (by positivity) ?_
    intro h hl
    calc
      _ = ∑ _y ∈ D with w _y = h, (1/h : ℝ)^2 :=
        sum_congr rfl fun _ hy => by rw [(mem_filter.mp hy).2]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,pow_two,←mul_assoc]
        exact (mul_le_mul_of_nonneg_right (hb h hl) (by positivity : (0:ℝ) ≤ 1/h)).trans_eq
          (by ring)

variable {M L : ℝ} {q : Ω → Ω → ℝ} {e₀ : Ω → Ω → ℝ}

theorem row_bound {e : Ω → ℝ} (hu : ∀ i ∈ I, 1 ≤ U i)
    (he : ∀ y ∈ D, 0 ≤ e y ∧ e y ≤ 1)
    (hM : ∑ y ∈ D, e y ≤ M) (hL : ∑ y ∈ D, (e y)^2 ≤ L) :
    ∑ y ∈ D, ∏ i ∈ I, (1+U i*e y) ≤
      D.card + (∑ i ∈ I, U i)*M + (3:ℝ)^I.card * (∏ i ∈ I, U i)*L := by
  have h := sum_le_sum (s:=D) fun y hy => (excess hu (he y hy).1 (he y hy).2).2.2
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←mul_sum,←mul_sum] at h
  refine h.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · exact mul_le_mul_of_nonneg_left hM (sum_nonneg (fun i hi => le_trans zero_le_one (hu i hi)))
  exact mul_le_mul_of_nonneg_left hL (le_trans zero_le_one (excess hu le_rfl zero_le_one).1)

theorem variance {s : ℝ} (hu : ∀ i ∈ I, 1 ≤ U i)
    (he : ∀ x ∈ D, ∀ y ∈ D, 0 ≤ e₀ x y ∧ e₀ x y ≤ 1)
    (hM : ∀ x ∈ D, ∑ y ∈ D, e₀ x y ≤ M)
    (hL : ∀ x ∈ D, ∑ y ∈ D, (e₀ x y)^2 ≤ L)
    (hq : ∀ x ∈ D, ∀ y ∈ D, q x y ≤ s^2 * ∏ i ∈ I, (1+U i*e₀ x y)) :
    (∑ x ∈ D, ∑ y ∈ D, q x y) - (D.card * s)^2 ≤
       D.card * s^2 * ((∑ i ∈ I, U i)*M + (3:ℝ)^I.card * (∏ i ∈ I, U i)*L) := by
  let C := (∑ i ∈ I, U i)*M + (3:ℝ)^I.card * (∏ i ∈ I, U i)*L
  have hx (x) (hx : x ∈ D) : ∑ y ∈ D, q x y ≤ s^2 * (D.card + C) := by
    apply le_trans (sum_le_sum (hq x hx))
    rw [←mul_sum]
    unfold C
    rw [←add_assoc]
    exact mul_le_mul_of_nonneg_left (row_bound hu (he x hx) (hM x hx) (hL x hx)) (sq_nonneg _)
  have hh := sum_le_sum hx
  rw [sum_const,nsmul_eq_mul] at hh
  change _ ≤ D.card * s^2 * C
  linarith only [hh]

end SidonArc
