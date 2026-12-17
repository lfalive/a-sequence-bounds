module

public import SidonBanks.Ranks

/-! # A uniform contraction of the weighted exceptional set -/

@[expose] public section

open Finset Real Filter
open scoped Classical
set_option maxHeartbeats 600000
noncomputable section
namespace SidonBanks

def need (n : ℕ) := lg (Nat.clog 2 n / 2) + 2

def meter (b h : ℕ) : ℝ := 1 / 2^(h-b)

lemma meter_pos (b h : ℕ) : 0 < meter b h := by unfold meter;positivity

lemma meter_le (b h : ℕ) : meter b h ≤ 1 := by
  exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)

lemma meter_anti (b : ℕ) {h t : ℕ} (ht : h ≤ t) : meter b t ≤ meter b h :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

lemma upper_meter (m b h : ℕ) :
    (2:ℝ)^m * meter b h ≤ 2^b * 2^(m-h) := by
  unfold meter
  rw [← pow_add,← mul_div_assoc, mul_one,div_le_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma lower_meter (m b h : ℕ) :
    (2:ℝ)^(m-h) ≤ 2^m * meter b h + 1 := by
  by_cases ht : m ≤ h
  · rw [Nat.sub_eq_zero_of_le ht,pow_zero]
    have := meter_pos b h
    exact le_add_of_nonneg_left (by positivity)
  apply le_add_of_le_of_nonneg _ (by norm_num)
  unfold meter
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def score (S : Finset ℕ) (k n : ℕ) := meter (need n) ((bankReps k n) ∩ S).card

def seg (k X : ℕ) := (Icc (2^k) X).filter Even

def amount (S : Finset ℕ) (k X : ℕ) := ∑ n ∈ seg k X, score S k n

lemma score_nn (S : Finset ℕ) (k n : ℕ) : 0 ≤ score S k n := (meter_pos ..).le

lemma seg_card (k X : ℕ) : (seg k X).card ≤ X := by
  apply (card_filter_le _ _).trans
  have : 0 < 2^k := by positivity
  rw [Nat.card_Icc];omega

lemma amount_nn (S : Finset ℕ) (k X : ℕ) : 0 ≤ amount S k X :=
  sum_nonneg fun _ _ => score_nn ..

lemma amount_le (S : Finset ℕ) (k X : ℕ) : amount S k X ≤ X := by
  apply (sum_le_sum (s:=seg k X) (f:=score S k) (g:=fun _ => (1:ℝ))
    (fun _ _ => meter_le ..)).trans
  simpa using (Nat.cast_le (α:=ℝ) |>.mpr (seg_card k X))

lemma active_seg {C X k j : ℕ} (hj : j ≤ k) : front (active C k) X ⊆ seg j X := by
  intro n hn
  obtain ⟨ha,hx⟩ := mem_filter.mp hn
  obtain ⟨_,hl,he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.pow_le_pow_right (by decide) hj).trans hl,hx⟩,he⟩

lemma charge_le {j k : ℕ} (hj : j ≤ k) (S : Finset ℕ) (n : ℕ) :
    (charge k S n:ℝ) ≤ 2^(2*k)*score S j n+1 := by
  have h : bankReps j n ∩ S ⊆ bankReps k n ∩ S := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_inter.mp hp
    obtain ⟨hr,hl⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hr,hl.trans (Nat.pow_le_pow_right (by decide) hj)⟩,h'⟩
  rw [charge_eq,Nat.cast_pow,Nat.cast_ofNat]
  apply (lower_meter _ (need n) _).trans
  exact add_le_add_left (mul_le_mul_of_nonneg_left (meter_anti _ (card_le_card h)) (by positivity)) _

lemma charge_total {j k : ℕ} (hj : j ≤ k) (S : Finset ℕ) (C X : ℕ) :
    (cum (active C k) (charge k S) X:ℝ) ≤ 2^(2*k)*amount S j X + X := by
  unfold cum amount
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun i _ => charge_le hj S i)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (active_seg hj)
    (fun _ _ _ => score_nn ..)) (by positivity))
    (Nat.cast_le.mpr ((card_le_card (active_seg hj)).trans (seg_card j X)))

lemma score_bound {k n C X : ℕ} (hn : n ∈ front (active C k) X) (T : Finset ℕ) :
    (2:ℝ)^(2*k)*score T k n ≤ 8*((k:ℝ)+2)*(charge k T n:ℝ) := by
  have hx := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).1).2
  have hh := Nat.clog_le_of_le_pow hx
  have hl : 2^need n ≤ 8*(k+2) := by
    unfold need
    rw [pow_add]
    have := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (lg_mono (by omega : Nat.clog 2 n / 2 ≤ k))).trans (lg_ceiling k)
    omega
  rw [charge_eq,Nat.cast_pow,Nat.cast_ofNat]
  exact (upper_meter ..).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity))

def current (T : Finset ℕ) (C k X : ℕ) := ∑ n ∈ front (active C k) X, score T k n

lemma collapse {F R Q U z X t s : ℝ}
    (hf : 1 ≤ F) (hq : 1 ≤ Q) (hX : 0 ≤ X)
    (hz : 0 ≤ z) (hs : 0 ≤ s) (hg : 4*Q ≤ F*R)
    (hu₁ : U ≤ F) (hu₂ : U ≤ 16*Q)
    (h : F^2*z ≤ Q^2*s+X) (h' : Q^2*t ≤ U*(z+X)) :
    t*Q ≤ s*R/4 + 17*X := by
  have hQ : 0 < Q := by linarith
  have h₁ : F*z ≤ Q*R*s/4+X := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < F)
    linarith only [h,mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ Q*s),
      mul_le_mul_of_nonneg_right hf hX]
  apply le_of_mul_le_mul_left _ hQ
  linarith only [h',h₁,mul_le_mul_of_nonneg_right hu₁ hz,mul_le_mul_of_nonneg_right hu₂ hX,
    mul_le_mul_of_nonneg_right hq hX]

lemma speed {S T : Finset ℕ} {C j k : ℕ}
    (ht : Reduction S T C k 8) (hj : j ≤ k)
    (hg : 4*2^k ≤ (k+2)^4*2^j) (X : ℕ) :
    current T C k X*2^k ≤ amount S j X*2^j/4 + 17*X := by
  let E := front (active C k) X
  let z := ∑ n ∈ E, debt (bankReps k) (2*k) T n
  have h₁ : (((k:ℝ)+2)^4)^2*z ≤ ((2:ℝ)^k)^2 * amount S j X + X := by
    rw [← pow_mul,← pow_mul,mul_comm k]
    exact le_trans (by exact_mod_cast ht X) (charge_total hj S C X)
  have h₂ : ((2:ℝ)^k)^2 * current T C k X ≤ 8*((k:ℝ)+2)*(z+X) := by
    rw [← pow_mul,mul_comm k,current,mul_sum]
    apply (sum_le_sum (fun n hn => score_bound hn T)).trans
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h₃ : (∑ n ∈ E, charge k T n) ≤ z+X := by
      unfold charge z
      rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
      exact Nat.add_le_add_left ((card_le_card (active_seg (le_refl k))).trans (seg_card _ _)) _
    exact_mod_cast h₃
  have h₄ : 8*((k:ℝ)+2) ≤ ((k:ℝ)+2)^4 := by
    have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [Nat.cast_nonneg (α:=ℝ) k] : 2 ≤ (k:ℝ)+2) 3
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (k:ℝ)+2)]
  have h₅ : 8*((k:ℝ)+2) ≤ 16*(2:ℝ)^k := by
    have hv : k < 2^k := Nat.lt_two_pow_self
    exact_mod_cast (show 8*(k+2) ≤ 16*2^k by omega)
  exact collapse (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k]))
    (one_le_pow₀ (by norm_num)) (by positivity) (by positivity)
    (amount_nn ..) (by exact_mod_cast hg) h₄ h₅ h₁ h₂

lemma split_amount {X C k : ℕ} (T : Finset ℕ) :
    amount T k X ≤ amount T k (X/2) + (scarce C k X).card + current T C k X := by
  let V := scarce C k X
  let G := front (active C k) X
  have hi : seg k X ⊆ (seg k (X/2) ∪ V) ∪ G := by
    intro n hn
    obtain ⟨hi,he⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    by_cases ht : n ≤ X/2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,ht⟩,he⟩))
    by_cases h : n ∈ requests C k
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h,hl,he⟩,hu⟩)
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,he⟩,h⟩))
  have hu (A B : Finset ℕ) :
      ∑ n ∈ A ∪ B, score T k n ≤ (∑ n ∈ A, score T k n) + ∑ n ∈ B, score T k n := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => score_nn ..)
  have hv : ∑ n ∈ V, score T k n ≤ (V.card:ℝ) := by
    apply (sum_le_sum (g:=fun _ => (1:ℝ)) (fun _ _ => meter_le ..)).trans
    simp
  exact (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => score_nn T k _)).trans
    ((hu _ _).trans (add_le_add_left ((hu _ _).trans (add_le_add_right hv _)) _))

end SidonBanks
