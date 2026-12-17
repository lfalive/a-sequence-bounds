module

public import SidonBanks.Drift

/-! # Propagation across scales and transfer to the final Sidon set -/

@[expose] public section

open Finset Real Filter
open scoped Classical
set_option maxHeartbeats 600000
noncomputable section
namespace SidonBanks

lemma loss_half (X : ℕ) : 4 * loss (X/2) ≤ 3 * loss X := by
  have h : 2 * (↑(X/2):ℝ) ≤ X := by exact_mod_cast (show 2*(X/2) ≤ X by omega)
  have h1 : 4 * Real.sqrt ↑(X/2) ≤ 3 * Real.sqrt X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith
  have hl : Real.log ↑(X/2) ≤ Real.log X := by
    rcases Nat.eq_zero_or_pos (X/2) with h0|hp
    · simpa only [h0,Nat.cast_zero,Real.log_zero] using Real.log_natCast_nonneg X
    exact Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (Nat.div_le_self _ _))
  unfold loss
  rw [← mul_assoc,← mul_assoc 3]
  exact mul_le_mul h1 (pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg (X/2)])
    (by linarith) _) (by have := Real.log_natCast_nonneg (X/2); positivity) (by positivity)

lemma basic_loss (X : ℕ) : Real.sqrt X ≤ loss X :=
  le_mul_of_one_le_right (Real.sqrt_nonneg (X:ℝ))
    (one_le_pow₀ (by linarith [Real.log_natCast_nonneg X]))

lemma slice_budget {X : ℕ} {B : ℝ} (hb : 0 ≤ B) :
    B*↑(X/2:ℕ)*loss (X/2) ≤ B*X*loss X / 2 := by
  have hl : 0 ≤ loss X := (Real.sqrt_nonneg _).trans (basic_loss X)
  have hv : loss (X/2) ≤ loss X := by
    have hh : 4*loss (X/2) ≤ 3*loss X := loss_half X
    linarith
  have h : 2*↑(X/2:ℕ) ≤ (X:ℝ) := by exact_mod_cast (show 2*(X/2) ≤ X by omega)
  apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ B*↑(X/2:ℕ))).trans
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ B*loss X)]

def Bound (B : ℝ) (S : Finset ℕ) (k : ℕ) :=
  ∀ X, amount S k X*2^k ≤ B*X*loss X

lemma start_control {k : ℕ} {B : ℝ} (S : Finset ℕ) (hb : (2:ℝ)^k ≤ B) :
    Bound B S k := by
  intro X
  rcases Nat.eq_zero_or_pos X with rfl|hx
  · simp [amount,seg]
  have hu := (Real.one_le_sqrt.mpr (show 1 ≤ (X:ℝ) by exact_mod_cast hx)).trans (basic_loss X)
  have he : 0 ≤ B := le_trans (by positivity) hb
  apply (mul_le_mul (amount_le S k X) hb (by positivity) (by positivity)).trans
  rw [mul_comm]
  exact le_mul_of_one_le_right (by positivity) hu

theorem carry {S T : Finset ℕ} {C k j : ℕ} {D B : ℝ}
    (hb : 136 ≤ B)
    (hc : 8*D ≤ B) (hh : SupplyEstimate C D)
    (hj : j ≤ k) (hg : 4*2^k ≤ (k+2)^4*2^j)
    (hs : Bound B S j)
    (hp : Reduction S T C k 8) : Bound B T k := by
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    have hB : 0 < B := by linarith
    have hl : 0 ≤ loss X := (Real.sqrt_nonneg _).trans (basic_loss X)
    by_cases hx : 2^k ≤ X
    swap
    · have hz : seg k X = ∅ := by unfold seg;rw [Icc_eq_empty_of_lt (by omega)];simp
      simp only [amount,hz,sum_empty,zero_mul]
      positivity
    have hx' : 0 < X := lt_of_lt_of_le (by positivity) hx
    by_cases hu : X ≤ 2^(2*k)
    swap
    · have hs' : (2:ℝ)^k ≤ Real.sqrt X := by
        rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul,mul_comm k]
        exact_mod_cast (show 2^(2*k) ≤ X by omega)
      apply (mul_le_mul (amount_le T k X) (hs'.trans (basic_loss X))
        (by positivity) (by positivity)).trans
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    have h₁ := (ih (X/2) (by omega)).trans (slice_budget (X:=X) hB.le)
    have h₂ := hh k X hx hu
    have hD := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (X:ℝ)*loss X)
    have h₃ := speed hp hj hg X
    have h₄ : 1 ≤ loss X := (Real.one_le_sqrt.mpr
      (show 1 ≤ (X:ℝ) by exact_mod_cast hx')).trans (basic_loss X)
    have h₅ : 136 ≤ B * loss X := hb.trans (le_mul_of_one_le_right hB.le h₄)
    have hx'' := mul_le_mul_of_nonneg_right (split_amount (C:=C) (X:=X) (k:=k) T) (by positivity : 0 ≤ (2:ℝ)^k)
    linarith only [h₁,h₂,hD,h₃,hx'',hs X,mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α:=ℝ) X)]

theorem all_stages {r C : ℕ} (hr : 0 < r) (hC : 0 < C)
    {D : ℝ} (h : SupplyEstimate C D) :
    ∃ A : Set ℕ, Quadratic A (768*C*(8+6)*r) ∧ ∃ B : ℝ, 136 ≤ B ∧
      ∀ i : ℕ, ∃ T : Finset ℕ, (T:Set ℕ) ⊆ A ∧ Bound B T (ladder r i) := by
  obtain ⟨A,ha,S,_,hs,hp⟩ := priority_sequence hr hC
  obtain ⟨K,hK⟩ := eventually_atTop.mp hp
  let B := max (max 136 ((2:ℝ)^(ladder r K))) (8*D)
  have hb : (2:ℝ)^(ladder r K) ≤ B := (le_max_right ..).trans (le_max_left ..)
  have hb' : 136 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have hc : 8*D ≤ B := le_max_right ..
  refine ⟨A,ha,B,hb',?_⟩
  suffices hc' : ∀ i, Bound B (S (i+1)) (ladder r i) from
    fun i => ⟨S (i+1),hs _,hc' i⟩
  intro i
  induction i with
  | zero =>
    apply start_control
    rw [ladder,pow_zero]
    linarith
  | succ i ih =>
    by_cases hk : K ≤ i+1
    · exact carry hb' hc h ((ladder_mono r) (Nat.lt_succ_self i)).le
        (ladder_ratio r i) ih (hK _ hk)
    exact start_control _ ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      ((ladder_mono r).monotone (by omega : i+1 ≤ K))).trans hb)

def factor (e : ℝ) (X : ℕ) := (Real.log X+2)^e

lemma factor_one {e : ℝ} (he : 0 ≤ e) (X : ℕ) : 1 ≤ factor e X :=
  Real.one_le_rpow (by linarith [Real.log_natCast_nonneg X]) he

def weight (e : ℝ) (X : ℕ) := loss X * factor e X

def base (n : ℕ) := lg (Nat.clog 2 n / 2)

def risk (A : Set ℕ) (H : ℝ) (n : ℕ) := meter (base n) (anchored A H n).card

def entire (X : ℕ) := (Icc 1 X).filter Even

def onWindow (A : Set ℕ) (F : ℕ → ℝ) (X : ℕ) := ∑ n ∈ window X, risk A (F n) n

def aggregate (A : Set ℕ) (F : ℕ → ℝ) (X : ℕ) := ∑ n ∈ entire X, risk A (F n) n

def Local (A : Set ℕ) (e B : ℝ) :=
  ∀ X : ℕ, ∀ H : ℝ, 0 < H → H ≤ (X:ℝ)/2 →
    onWindow A (fun _ => H) X * H ≤ B*X*weight e X

lemma risk_mono (A : Set ℕ) (n : ℕ) {H H' : ℝ} (hh : H ≤ H') :
    risk A H' n ≤ risk A H n := by
  apply meter_anti
  apply card_le_card
  intro p hp
  obtain ⟨ht,hl⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨ht,hl.trans hh⟩

lemma risk_bound {n k : ℕ} {T : Finset ℕ} {A : Set ℕ} {H : ℝ}
    (ha : Sidon A) (ht : (T:Set ℕ) ⊆ A) (hh : (2:ℝ)^k ≤ H) : risk A H n ≤ score T k n := by
  have he : bankReps k n ∩ T ⊆
      anchored A H n ∪ ((reps n).filter fun p => p ∈ A ∧ n-p ∈ A) := by
    intro p hp
    obtain ⟨h,hu⟩ := mem_inter.mp hp
    have ha' : p ∈ A := ht hu
    obtain ⟨hr,hp'⟩ := mem_filter.mp h
    by_cases h' : n-p ∈ A
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,ha',h'⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hr,ha',h'⟩,
      le_trans (by exact_mod_cast hp' : (p:ℝ) ≤ 2^k) hh⟩)
  have hs := (card_le_card he).trans (card_union_le _ _)
  have hi := internal_pair ha n
  unfold risk score meter base need
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

lemma window_nn (A : Set ℕ) (F : ℕ → ℝ) (X : ℕ) : 0 ≤ onWindow A F X :=
  sum_nonneg fun _ _ => (meter_pos ..).le

lemma window_le (A : Set ℕ) (F : ℕ → ℝ) (X : ℕ) : onWindow A F X ≤ X := by
  have hv : (window X).card ≤ X := (card_filter_le _ _).trans (by rw [Nat.card_Ioc];omega)
  apply (sum_le_sum (s:=window X) (f:=fun n => risk A (F n) n) (g:=fun _ => (1:ℝ))
    (fun _ _ => meter_le ..)).trans
  simpa using Nat.cast_le (α:=ℝ) |>.mpr hv

lemma to_window {A : Set ℕ} {B H : ℝ} {k X : ℕ} {T : Finset ℕ}
    (ha : Sidon A) (ht : (T:Set ℕ) ⊆ A) (hc : Bound B T k)
    (hh : (2:ℝ)^k ≤ H) (hu : H ≤ (X:ℝ)/2) :
    onWindow A (fun _ => H) X * 2^k ≤ B*X*loss X := by
  have hle : 2*2^k ≤ X := by exact_mod_cast (show 2*(2:ℝ)^k ≤ X by linarith)
  have hs : window X ⊆ seg k X := by
    intro n hn
    obtain ⟨hm,he⟩ := mem_filter.mp hn
    obtain ⟨hl,hx⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,he⟩
  have hx : onWindow A (fun _ => H) X ≤ amount T k X :=
    (sum_le_sum (fun _ _ => risk_bound ha ht hh)).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => score_nn ..))
  exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans (hc X)

theorem local_risk {C : ℕ} {D e : ℝ} (hC : 0 < C) (hc : SupplyEstimate C D) (he : 0 < e) :
    ∃ K : ℕ, 0 < K ∧ ∃ A : Set ℕ, Quadratic A K ∧
    ∃ B : ℝ, 1 ≤ B ∧ Local A e B := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1/e)
  have hr' : 0 < (r:ℝ) := by exact lt_trans (by positivity) hr
  have hr₀ := Nat.cast_pos.mp hr'
  have hr₁ : 1/(r:ℝ) ≤ e := (div_le_iff₀ hr').mpr (by linarith [(div_lt_iff₀ he).mp hr])
  obtain ⟨A,ha,B,hb,h⟩ := all_stages hr₀ hC hc
  refine ⟨_,by positivity,A,ha,16*B,by linarith,?_⟩
  intro X H hp hu
  have hx : 0 < (X:ℝ) := by linarith
  have hb' : 0 < B := by linarith
  have hl := factor_one he.le X
  have hl' : 1 ≤ loss X := (Real.one_le_sqrt.mpr (show 1 ≤ (X:ℝ) by
    exact_mod_cast (show 1 ≤ X from Nat.cast_pos.mp hx))).trans (basic_loss X)
  by_cases hh : 1 < H
  swap
  · have hc' := window_le A (fun _ => H) X
    have hw : 1 ≤ weight e X := one_le_mul_of_one_le_of_one_le hl' hl
    apply (mul_le_of_le_one_right (window_nn ..) (not_lt.mp hh)).trans
    apply hc'.trans
    exact (le_mul_of_one_le_left hx.le (by linarith : 1 ≤ 16*B)).trans
      (le_mul_of_one_le_right (by positivity) hw)
  obtain ⟨i,h₀,h₁⟩ := first_level (ladder_mono r) rfl hh
  obtain ⟨T,ht,hct⟩ := h i
  have hx' : 2 ≤ X := by exact_mod_cast (show (2:ℝ) ≤ X by linarith)
  have hh' := (coarse hr₀ hx' (by linarith) h₀ h₁).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ Real.log X+2 by linarith [Real.log_natCast_nonneg X]) hr₁) (by positivity))
  have ht' := to_window ha.2.1 ht hct h₀.le hu
  apply (mul_le_mul_of_nonneg_left hh' (window_nn ..)).trans
  change _ * (16*2^ladder r i * factor e X) ≤ _
  unfold weight
  linarith only [mul_le_mul_of_nonneg_right ht' (by linarith : 0 ≤ factor e X)]

end SidonBanks
