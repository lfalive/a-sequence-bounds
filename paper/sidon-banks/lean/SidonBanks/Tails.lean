module

public import SidonBanks.Propagation

/-! # Varying the height with the integer being represented -/

@[expose] public section

open Finset Real Filter
open scoped Classical
set_option maxHeartbeats 600000
noncomputable section
namespace SidonBanks

lemma loss_pos {X : ℕ} (hx : 0 < X) : 0 < loss X := by
  have h0 := Real.log_natCast_nonneg X
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  unfold loss
  positivity

lemma loss_step {X n : ℕ} (hn : n ∈ Ioc (X/2) X) :
    loss X ≤ 16*loss n := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
  have h : (X:ℝ) ≤ 2*n := by exact_mod_cast (show X ≤ 2*n by omega)
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : Real.sqrt X ≤ 2*Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hx.le]
    linarith
  have hl := Real.log_le_log hx h
  rw [Real.log_mul (by norm_num) hp.ne'] at hl
  have hl' : Real.log X+2 ≤ 2*(Real.log n+2) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Real.log_natCast_nonneg n]
  unfold loss
  have hxp := Real.log_natCast_nonneg X
  exact (mul_le_mul hs (pow_le_pow_left₀ (by linarith) hl' 3) (by positivity)
    (by positivity)).trans_eq (by ring)

lemma weight_pos {X : ℕ} {e : ℝ} (hx : 0 < X) (he : 0 ≤ e) :
    0 < weight e X := mul_pos (loss_pos hx) (by linarith [factor_one he X])

lemma weight_half {e : ℝ} (he : 0 ≤ e) (X : ℕ) :
    4 * weight e (X/2) ≤ 3 * weight e X := by
  have hl : Real.log ↑(X/2:ℕ) ≤ Real.log X := by
    by_cases h : X/2 = 0
    · rw [h,Nat.cast_zero,Real.log_zero];exact Real.log_natCast_nonneg X
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < X/2))
      (Nat.cast_le.mpr (by omega))
  have h₀ : 0 ≤ Real.log ↑(X/2:ℕ)+2 := by linarith [Real.log_natCast_nonneg (X/2)]
  have hh : factor e (X/2) ≤ factor e X :=
    Real.rpow_le_rpow h₀ (by linarith) he
  have h : 0 ≤ loss X := (Real.sqrt_nonneg _).trans (basic_loss X)
  unfold weight
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul (loss_half X) hh (by linarith [factor_one he (X/2)]) (by positivity)

lemma weight_step {X n : ℕ} {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hn : n ∈ Ioc (X/2) X) : weight e X ≤ 32*weight e n := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
  have h : (X:ℝ) ≤ 2*n := by exact_mod_cast (show X ≤ 2*n by omega)
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl := Real.log_le_log hx h
  rw [Real.log_mul (by norm_num) hp.ne'] at hl
  have hl' : Real.log X+2 ≤ 2*(Real.log n+2) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Real.log_natCast_nonneg n]
  have hf : factor e X ≤ 2 * factor e n := by
    have h₀ : 0 ≤ Real.log n+2 := by linarith [Real.log_natCast_nonneg n]
    have hu := Real.rpow_le_rpow (by linarith [Real.log_natCast_nonneg X]) hl' he
    rw [Real.mul_rpow (by norm_num) h₀] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he').trans_eq (Real.rpow_one _))
      (by positivity))
  unfold weight
  have h' := loss_pos (show 0 < n by omega)
  exact (mul_le_mul (loss_step hn) hf (by linarith [factor_one he X]) (by positivity)).trans_eq
    (by ring)

lemma aggregate_step (A : Set ℕ) (F : ℕ → ℝ) (X : ℕ) :
    aggregate A F X ≤ aggregate A F (X/2) + onWindow A F X := by
  have h : entire X ⊆ entire (X/2) ∪ window X := by
    intro n hn
    obtain ⟨h,he⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    by_cases hh : n ≤ X/2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,hh⟩,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,h2⟩,he⟩)
  unfold aggregate onWindow
  rw [← sum_union_inter]
  apply le_add_of_le_of_nonneg
  · exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (meter_pos ..).le)
  exact sum_nonneg (fun _ _ => (meter_pos ..).le)

def Total (A : Set ℕ) (e B : ℝ) :=
  ∀ (X : ℕ) (t : ℝ), 0 < t →
    aggregate A (fun n => t*weight e n) X ≤ B*(X/t + weight e X)

theorem total_bound {A : Set ℕ} {B e : ℝ} (hb : 1 ≤ B)
    (he : 0 ≤ e) (he' : e ≤ 1) (ha : Local A e B) :
    Total A e (64*B) := by
  have hb' : 0 < B := by linarith
  intro X t ht
  let F := fun n => t*weight e n
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hx : X = 0
    · subst X; simp [aggregate,entire,weight,loss]
    have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
    have hl := weight_pos (Nat.pos_of_ne_zero hx) he
    let H := min ((X:ℝ)/2) (t*weight e X/32)
    have hpos : 0 < H := lt_min (by positivity) (by positivity)
    have hle : H ≤ (X:ℝ)/2 := min_le_left _ _
    have hi : onWindow A F X ≤ onWindow A (fun _ => H) X := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hm,_⟩ := mem_filter.mp hn
      have hf : H ≤ F n := (min_le_right ..).trans (by
        unfold F
        linarith only [mul_le_mul_of_nonneg_left (weight_step he he' hm) ht.le])
      exact risk_mono A n hf
    have hu := (mul_le_mul_of_nonneg_right hi hpos.le).trans
      (ha X H hpos hle)
    have hm : onWindow A F X ≤ 32*B*(X/t)+2*B*weight e X := by
      apply le_of_mul_le_mul_right _ hpos
      apply hu.trans
      unfold H
      rcases min_choice ((X:ℝ)/2) (t*weight e X/32) with he|he
      · rw [he]
        have hnn : 0 ≤ 32*B*(X/t) := by positivity
        linarith only [mul_nonneg hnn hp.le, show 0 ≤ B*X*weight e X by positivity]
      · rw [he]
        field_simp
        nlinarith [mul_pos hl ht]
    apply (aggregate_step A F X).trans
    apply (add_le_add (ih (X/2) (by omega)) hm).trans
    have hh : 2 * (↑(X/2):ℝ) ≤ X := by exact_mod_cast (show 2*(X/2) ≤ X by omega)
    have ht' := div_le_div_of_nonneg_right hh ht.le
    rw [mul_div_assoc] at ht'
    linarith only [mul_le_mul_of_nonneg_left (weight_half he X) hb'.le,
      mul_le_mul_of_nonneg_left ht' hb'.le,mul_pos hb' hl]

def deficient (A : Set ℕ) (F : ℕ → ℝ) (s X : ℕ) :=
  (entire X).filter fun n => (anchored A (F n) n).card < base n + s

lemma tail_count (A : Set ℕ) (F : ℕ → ℝ) (s X : ℕ) :
    ((deficient A F s X).card:ℝ) ≤ 2^s*aggregate A F X := by
  let V := deficient A F s X
  have h (n) (hn : n ∈ V) : 1 ≤ 2^s*risk A (F n) n := by
    have hh := (mem_filter.mp hn).2
    unfold risk meter
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hv := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (show V ⊆ entire X from filter_subset ..) (fun _ _ _ => (meter_pos ..).le)) (by positivity))

end SidonBanks
