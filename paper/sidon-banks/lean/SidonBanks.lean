module

public import SidonBanks.Tails

/-! # Uniform sparse Sidon sets for small prime summands

The theorem `transfer` uses only the explicit hypothesis `SupplyEstimate`.
The paper deduces that hypothesis under Dirichlet GRH. -/

@[expose] public section

open Finset Real Filter
open scoped Classical
set_option maxHeartbeats 600000
noncomputable section
namespace SidonBanks

lemma log_power_small {d : ℝ} (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, (Real.log X+2)^d ≤ Real.sqrt X := by
  have h := (isLittleO_log_rpow_rpow_atTop d (by norm_num : (0:ℝ)<1/2)).bound
    (by positivity : 0 < 1/((2:ℝ)^d))
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h,ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 2)]
    with X hh h2
  have hx := Real.log_natCast_nonneg X
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx d),
    ← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg (X:ℝ))] at hh
  have hg := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log X+2)
    (by linarith : Real.log X+2 ≤ 2*Real.log X) hd.le
  rw [Real.mul_rpow (by norm_num) hx] at hg
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at hh
  linarith

lemma height_formula (n : ℕ) (d e : ℝ) :
    (Real.log n+2)^d * weight e n =
      Real.sqrt n * (Real.log n+2)^(3+e+d) := by
  have hn : 0 < Real.log n+2 := by linarith [Real.log_natCast_nonneg n]
  rw [Real.rpow_add hn,Real.rpow_add hn,Real.rpow_ofNat]
  unfold weight loss factor;ring

lemma compare {A : Set ℕ} {F G : ℕ → ℝ} {X : ℕ}
    (hh : ∀ n, 1 ≤ n → n ≤ X → G n ≤ F n) :
    aggregate A F X ≤ aggregate A G X := by
  apply sum_le_sum
  intro n hn
  have hx := mem_Icc.mp (mem_filter.mp hn).1
  exact risk_mono _ _ (hh n hx.1 hx.2)

lemma linear {A : Set ℕ} {B e : ℝ} (he : 0 ≤ e) (hb : 1 ≤ B) (h : Local A e B)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (X : ℕ) :
    aggregate A (fun n => u*n) X * u ≤ 8*B*weight e X := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hx : X = 0
    · subst X;simp [aggregate,entire,weight,loss]
    have hx' : 0 < (X:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
    let H := u*X/2
    have hh : 0 < H := by unfold H; positivity
    have hl : H ≤ (X:ℝ)/2 := by unfold H;linarith [mul_le_of_le_one_left hx'.le hu']
    have h₁ : onWindow A (fun n => u*n) X ≤ onWindow A (fun _ => H) X := by
      apply sum_le_sum
      intro i hi
      have h' := (mem_Ioc.mp (mem_filter.mp hi).1).1
      have hX : (X:ℝ) ≤ 2*i := by exact_mod_cast (by omega : X ≤ 2*i)
      apply risk_mono
      unfold H
      linarith only [mul_le_mul_of_nonneg_left hX hu.le]
    have h₂ := (mul_le_mul_of_nonneg_right h₁ hh.le).trans (h X H hh hl)
    have h₃ : onWindow A (fun n => u*n) X*u ≤ 2*B*weight e X := by
      apply le_of_mul_le_mul_right _ hx'
      unfold H at h₂;linarith only [h₂]
    have h₄ := ih (X/2) (by omega)
    have h₅ := mul_le_mul_of_nonneg_left (weight_half he X) (by linarith : 0 ≤ B)
    apply (mul_le_mul_of_nonneg_right (aggregate_step ..) hu.le).trans
    linarith only [h₃,h₄,h₅]

theorem at_power {A : Set ℕ} {B e : ℝ} (he : 0 ≤ e) (hb : 1 ≤ B) (h : Local A e B)
    {θ : ℝ} (hu : θ ≤ 1) {X : ℕ} (hx : 1 ≤ X) :
    aggregate A (fun n => (n:ℝ)^θ) X * (X:ℝ)^θ ≤ 8*B*X*weight e X := by
  let u := (X:ℝ)^(θ-1)
  have h₀ : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hx' : 0 < (X:ℝ) := by linarith
  have hp : 0 < u := by unfold u; positivity
  have hl : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h₀ (by linarith)
  have hh (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ X) : u*n ≤ (n:ℝ)^θ := by
    have hv : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hh' : u ≤ (n:ℝ)^(θ-1) :=
      Real.rpow_le_rpow_of_nonpos hv (by exact_mod_cast hn') (by linarith)
    apply (mul_le_mul_of_nonneg_right hh' hv.le).trans
    rw [Real.rpow_sub hv,Real.rpow_one,div_mul_cancel₀ _ hv.ne']
  have hm := (mul_le_mul_of_nonneg_right (compare (A:=A) (X:=X)
    (G:=fun n => u*n) (F:=fun n => (n:ℝ)^θ) hh) hp.le).trans (linear he hb h hp hl X)
  unfold u at hm
  rw [Real.rpow_sub hx',Real.rpow_one,← mul_div_assoc,div_le_iff₀ hx'] at hm
  linarith only [hm]

theorem total_log {A : Set ℕ} {e B : ℝ} (hne : 0 ≤ e) (hb : 0 < B) (ha : Total A e B)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop,
      aggregate A (fun n => Real.sqrt n * (Real.log n+2)^(3+e+d)) X *
        (Real.log X+2)^d ≤ (1+B*(2^d+1))*X := by
  filter_upwards [log_power_small hd,log_power_small (show 0 < d+e+3 by linarith),
    eventually_ge_atTop 1] with X hd1 hd2 hx
  have hx0 : (0:ℝ) < X := by exact_mod_cast hx
  have hl : 0 < Real.log X+2 := by linarith [Real.log_natCast_nonneg X]
  let t := (Real.log X+2)^d / 2^d
  have ht : 0 < t := by unfold t; positivity
  let F := fun n : ℕ => (Real.log n+2)^d * weight e n
  let G := fun n : ℕ => t*weight e n
  let M := ⌊Real.sqrt X⌋₊
  have hi : aggregate A F X ≤ M + aggregate A G X := by
    let E := (entire X).filter (· ≤ M)
    have hE : E ⊆ Icc 1 M := by
      intro n hn
      obtain ⟨h,h'⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1,h'⟩
    have h₀ : (∑ n ∈ E, risk A (F n) n) ≤ (M:ℝ) := by
      apply (sum_le_sum (g:=fun _ => (1:ℝ)) (fun _ _ => meter_le ..)).trans
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr ((card_le_card hE).trans_eq (by rw [Nat.card_Icc,Nat.add_sub_cancel]))
    have h₁ : (∑ n ∈ (entire X).filter (fun n => ¬n ≤ M), risk A (F n) n) ≤ aggregate A G X := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (show (entire X).filter (fun n => ¬ n ≤ M) ⊆ entire X from filter_subset ..)
        (f:=fun n => risk A (G n) n) (fun _ _ _ => (meter_pos ..).le))
      apply sum_le_sum
      intro n hn
      obtain ⟨hm,hh⟩ := mem_filter.mp hn
      have hn0 := (mem_Icc.mp (mem_filter.mp hm).1).1
      have hs := Nat.lt_of_floor_lt (lt_of_not_ge hh)
      have hn' := Real.log_le_log (Real.sqrt_pos.mpr hx0) hs.le
      rw [Real.sqrt_eq_rpow,Real.log_rpow hx0] at hn'
      have hg : t ≤ (Real.log n+2)^d := by
        unfold t
        rw [← Real.div_rpow hl.le (by norm_num)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hd.le
      exact risk_mono A n (mul_le_mul_of_nonneg_right hg (weight_pos hn0 hne).le)
    unfold aggregate
    rw [← sum_filter_add_sum_filter_not _ (fun n => n ≤ M)]
    exact add_le_add h₀ h₁
  have hsum := hi.trans (add_le_add (Nat.floor_le (Real.sqrt_nonneg (X:ℝ))) (ha X t ht))
  simp only [F,height_formula] at hsum
  apply (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ (Real.log X+2)^d)).trans
  have h1 := mul_le_mul_of_nonneg_left hd1 (Real.sqrt_nonneg (X:ℝ))
  have h2 := mul_le_mul_of_nonneg_left hd2 (Real.sqrt_nonneg (X:ℝ))
  rw [Real.mul_self_sqrt hx0.le] at h1 h2
  rw [Real.rpow_add hl,Real.rpow_add hl,Real.rpow_ofNat] at h2
  have he : (X:ℝ)/t * (Real.log X+2)^d = X * 2^d := by unfold t; field_simp
  unfold weight factor loss
  linarith only [h1,mul_le_mul_of_nonneg_left h2 hb.le,congrArg (fun z => B*z) he]

def UniformTail (A : Set ℕ) (e B : ℝ) : Prop :=
  Local A e B ∧ Total A e (64*B) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ X : ℕ, 1 ≤ X →
        aggregate A (fun n => (n:ℝ)^θ) X * (X:ℝ)^θ ≤ 8*B*X*weight e X ∧
        ∀ s : ℕ, ((deficient A (fun n => (n:ℝ)^θ) s X).card:ℝ) * (X:ℝ)^θ ≤
          2^s*(8*B*X*weight e X)) ∧
    (∀ d : ℝ, 0 < d → ∀ᶠ X : ℕ in atTop,
      let F := fun n : ℕ => Real.sqrt n * (Real.log n+2)^(3+e+d)
      aggregate A F X * (Real.log X+2)^d ≤ (1+64*B*(2^d+1))*X ∧
      ∀ s : ℕ, ((deficient A F s X).card:ℝ) * (Real.log X+2)^d ≤ 2^s*((1+64*B*(2^d+1))*X))

lemma extra {A : Set ℕ} {F : ℕ → ℝ} {X : ℕ} {u v : ℝ}
    (hu : 0 ≤ u) (h : aggregate A F X * u ≤ v) (s : ℕ) :
    ((deficient A F s X).card:ℝ)*u ≤ 2^s*v := by
  apply (mul_le_mul_of_nonneg_right (tail_count A F s X) hu).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- A single Sidon set for all the heights and all the multiplicity thresholds. -/
theorem transfer {C : ℕ} {D e : ℝ} (hC : 0 < C) (hc : SupplyEstimate C D)
    (he : 0 < e) (hu : e ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ ∃ A : Set ℕ, Quadratic A K ∧
    ∃ B : ℝ, 1 ≤ B ∧ UniformTail A e B := by
  obtain ⟨K,hK,A,ha,B,hb,hl⟩ := local_risk hC hc he
  have ht := total_bound hb he.le hu hl
  refine ⟨K,hK,A,ha,B,hb,hl,ht,?_,?_⟩
  · intro θ _ hθ X hx
    have h := at_power he.le hb hl hθ hx
    exact ⟨h,extra (by positivity) h⟩
  intro d hd
  filter_upwards [total_log he.le (by linarith : 0 < 64*B) ht hd] with X hh
  have hl' := Real.log_natCast_nonneg X
  exact ⟨hh,extra (by positivity) hh⟩

end SidonBanks
