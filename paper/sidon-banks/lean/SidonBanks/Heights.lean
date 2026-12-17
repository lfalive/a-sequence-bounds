module

public import SidonBanks.Selection

/-! # The prime sets, the analytic hypothesis and the ladder of heights -/

@[expose] public section

open Finset Real Filter
open scoped Classical
set_option maxHeartbeats 600000
noncomputable section
namespace SidonBanks

def initial (A : Set ℕ) (m : ℕ) := (range m).filter fun p => p ∈ A

def reps (n : ℕ) := (range (n+1)).filter fun p => p.Prime ∧ (n-p).Prime

lemma reps_proper (n p : ℕ) (h : p ∈ reps n) : p ≤ n ∧ p.Prime :=
  ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1),(mem_filter.mp h).2.1⟩

def bankReps (k n : ℕ) := (reps n).filter (fun p : ℕ => p ≤ 2^k)

def requests (C k : ℕ) := (Icc 1 (2^(2*k))).filter fun n =>
  2^k ≤ C*k^2 * (bankReps k n).card

lemma bank_supply {m C k : ℕ} (hc : 2*k^3 * cost k ≤ 2^k)
    (hm : m ≤ quota (k+1)) (hk : C ≤ k) (hk' : 0 < k)
    (hcount : k * (choices k).card ≤ 12*2^k) :
    Supply (bankReps k) (choices k) (requests C k) (24*C*k) m := by
  let t := C*k^2
  have htk : t ≤ k^3 := (Nat.mul_le_mul_right _ hk).trans_eq (by ring)
  have hsave (j : ℕ) (hj : 2^k ≤ 2*t*j) : (choices k).card ≤ 24*C*k*j := by
    apply le_of_mul_le_mul_left _ hk'
    exact hcount.trans ((Nat.mul_le_mul_left 12 hj).trans_eq (by unfold t; ring))
  intro S hs n hn
  have hsz := hs.trans hm
  let D := choices k \ forbidden S
  let U := bankReps k n ∩ D
  have hn : 2^k ≤ t*(bankReps k n).card := (mem_filter.mp hn).2
  have he : bankReps k n \ D ⊆ range (Nat.sqrt (2^k)+1) ∪ forbidden S := by
    intro p h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    obtain ⟨hr',hle⟩ := mem_filter.mp h1
    have hr := (reps_proper _ _ hr').2
    by_contra hno
    rw [mem_union,mem_range] at hno
    exact h2 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hr,by omega⟩,by tauto⟩)
  have hv : (bankReps k n \ D).card ≤ cost k := by
    apply (card_le_card he).trans
    apply (card_union_le _ _).trans
    rw [card_range]
    have hu := (forbidden_size S).trans (Nat.add_le_add
      (Nat.add_le_add (Nat.pow_le_pow_left hsz 3) (Nat.pow_le_pow_left hsz 2)) hsz)
    unfold cost
    omega
  have h1 : 2^k ≤ 2*t * U.card := by
    have hu : (bankReps k n).card ≤ cost k + U.card := by
      unfold U
      have := card_sdiff_add_card_inter (bankReps k n) D
      omega
    have h2 := Nat.mul_le_mul_left t hu
    rw [mul_add] at h2
    have hx := Nat.mul_le_mul_right (cost k) htk
    linarith
  have h2 : 0 < U.card := by
    by_contra! hzero
    have : U.card=0 := by omega
    rw [this,mul_zero] at h1
    exact Nat.not_lt_of_le h1 (by positivity)
  exact ⟨lt_of_lt_of_le h2 (card_le_card inter_subset_right),
    (card_le_card sdiff_subset).trans (hsave U.card h1)⟩

def crossPairs (A : Set ℕ) (n : ℕ) :=
  (reps n).filter fun p => p ∈ A ∧ n-p ∉ A

/-- At most one unordered internal pair, even on the diagonal. -/
lemma internal_pair {A : Set ℕ} (ha : Sidon A) (n : ℕ) :
    ((reps n).filter fun p => p ∈ A ∧ n-p ∈ A).card ≤ 2 := by
  let S := (reps n).filter fun p => p ∈ A ∧ n-p ∈ A
  rcases S.eq_empty_or_nonempty with h|⟨p,hp⟩
  · change S.card ≤ 2
    simp [h]
  obtain ⟨hr,hp,hq⟩ := mem_filter.mp hp
  have hle := (reps_proper _ _ hr).1
  have hs : S ⊆ {p,n-p} := by
    intro x hx
    obtain ⟨hx,hx',hy⟩ := mem_filter.mp hx
    have hle' := (reps_proper _ _ hx).1
    simpa only [mem_insert,mem_singleton] using ha x hx' (n-x) hy p hp (n-p) hq (by omega)
  exact (card_le_card hs).trans (by simpa using card_insert_le p ({n-p}:Finset ℕ))

def anchored (A : Set ℕ) (H : ℝ) (n : ℕ) :=
  (crossPairs A n).filter (fun p : ℕ => (p:ℝ) ≤ H)

def Quadratic (A : Set ℕ) (D : ℕ) :=
  (∀ p ∈ A, Nat.Prime p) ∧ Sidon A ∧
    ∀ m : ℕ, (initial A m).card ≤ D*(Nat.clog 2 m)^2

def loss (X : ℕ) := Real.sqrt X * (Real.log X+2)^3

def window (X : ℕ) := (Ioc (X/2) X).filter Even

def scarce (C k X : ℕ) := window X \ requests C k

/-- The sole analytic hypothesis in the transfer theorem. -/
def SupplyEstimate (C : ℕ) (D : ℝ) :=
  ∀ k X : ℕ, 2^k ≤ X → X ≤ 2^(2*k) →
    ((scarce C k X).card:ℝ)*2^k ≤ D*X*loss X

def lg (k : ℕ) := Nat.clog 2 (k+2)
def copies (N : ℕ) (U : Finset ℕ) :=
  (U.sigma fun n => range (N/n+1)).image (fun x => Nat.pair x.1 x.2)

lemma copy_count (N : ℕ) (U : Finset ℕ) :
    (copies N U).card = ∑ n ∈ U, (N/n+1) := by
  unfold copies
  rw [card_image_of_injective]
  · simp [card_sigma]
  · rintro ⟨n,i⟩ ⟨m,j⟩ h
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp h
    rfl

lemma copy_upper {k : ℕ} {U : Finset ℕ} (hu : U ⊆ Icc 1 (2^(2*k))) :
    (copies (2^(2*k)) U).card ≤ (2*k+2)*2^(2*k) := by
  let N := 2^(2*k)
  have hn : 0 < N := by unfold N; positivity
  have hh := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  have hl : Real.log N ≤ 2*k := by
    dsimp only [N]
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    push_cast
    exact mul_le_of_le_one_right (by positivity) (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hdiv : (↑(∑ n ∈ U, N/n):ℝ) ≤ (N:ℝ) * (1+2*k) := by
    have h1 := mul_le_mul_of_nonneg_left (hh.trans (add_le_add_right hl 1))
      (Nat.cast_nonneg (α:=ℝ) N)
    apply le_trans _ h1
    rw [mul_sum,Nat.cast_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro n h
    rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr (show 0<n from (mem_Icc.mp (hu h)).1))]
    exact_mod_cast Nat.div_mul_le_self _ _
  have hcard : U.card ≤ N := (card_le_card hu).trans_eq (by rw [Nat.card_Icc,Nat.add_sub_cancel])
  rw [copy_count,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  change (∑ n ∈ U, N/n)+U.card ≤ (2*k+2)*N
  have hnat : (∑ n ∈ U, N/n) ≤ N*(1+2*k) := by exact_mod_cast hdiv
  linarith

def copyReps (k i : ℕ) := bankReps k i.unpair.1

def bills (C d k : ℕ) := ((d+6)*lg k)*(2*(24*C*k))

lemma lg_mono : Monotone lg := fun _ _ h => Nat.clog_mono_right _ (by omega)
lemma lg_bound (k : ℕ) : lg k ≤ k+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self

lemma clog_upper {X : ℕ} (hx : 2 ≤ X) : (Nat.clog 2 (X+1):ℝ) ≤ 4*Real.log X := by
  let k := Nat.clog 2 (X+1)
  have hh : 2^k.pred ≤ X := Nat.le_of_lt_succ (Nat.pow_pred_clog_lt_self 2 (by omega))
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
  have ht := Real.log_le_log (by positivity : (0:ℝ) < 2^k.pred)
    (by exact_mod_cast hh : (2:ℝ)^k.pred ≤ X)
  rw [Real.log_pow,Nat.pred_eq_sub_one,Nat.cast_sub hk,Nat.cast_one] at ht
  have hu := Real.log_le_log (by norm_num : (0:ℝ)<2) (Nat.cast_le.mpr hx)
  have hl : (k:ℝ) ≤ 4*Real.log X := by
    linarith [Real.log_two_gt_d9,mul_le_mul_of_nonneg_left
      (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) k)]
  exact hl

variable {w : ℕ → ℕ}

lemma first_level (hw : StrictMono w) (hz : w 0 = 0) {H : ℝ} (hh : 1 < H) :
    ∃ i : ℕ, (2:ℝ)^(w i) < H ∧ H ≤ (2:ℝ)^(w (i+1)) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hw.tendsto_atTop
  have he : ∃ j, H ≤ (2:ℝ)^(w j) := (ht.eventually_ge_atTop H).exists
  have hh' := Nat.find_spec he
  have hpos : Nat.find he ≠ 0 := by
    intro h0
    rw [h0,hz,pow_zero] at hh'
    linarith
  refine ⟨Nat.find he - 1,lt_of_not_ge (Nat.find_min he (by omega)),?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

def ladder (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ladder r n + lg (ladder r n) / r + 1

lemma ladder_mono (r : ℕ) : StrictMono (ladder r) :=
  strictMono_nat_of_lt_succ (by intro i; rw [ladder];exact Nat.lt_succ_of_le (Nat.le_add_right _ _))

lemma ladder_skip (r i : ℕ) : ladder r (i+1) ≤ 2*(ladder r i+1) := by
  rw [ladder]
  have := (Nat.div_le_self (lg (ladder r i)) r).trans (lg_bound _)
  omega

def credit (C d r k : ℕ) := 48*C*(d+6)*r*k^2

lemma installment (C d r i : ℕ) (hr : 0 < r) :
    credit C d r (ladder r i) + bills C d (ladder r i) ≤
      credit C d r (ladder r (i+1)) := by
  let k := ladder r i
  have h : lg k < r*(lg k/r+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_lt (lg k) hr
    have ht := Nat.mod_add_div (lg k) r
    omega
  have ht : r*k^2 + lg k*k ≤ r*(k+lg k/r+1)^2 := by
    apply (Nat.add_le_add_left (Nat.mul_le_mul_right k h.le) _).trans
    have hv : k ≤ k+lg k/r+1 := (Nat.le_add_right _ _).trans (Nat.le_succ _)
    linarith only [Nat.mul_le_mul_left (r*(k+lg k/r+1)) hv]
  unfold bills credit
  rw [ladder]
  change 48*C*(d+6)*r*k^2 + (d+6)*lg k*(2*(24*C*k)) ≤ 48*C*(d+6)*r*(k+lg k/r+1)^2
  linarith only [Nat.mul_le_mul_left (48*C*(d+6)) ht]

lemma ladder_quota (C d r : ℕ) :
    ∀ᶠ i : ℕ in atTop, credit C d r (ladder r (i+1)) ≤ quota (ladder r i + 1) := by
  filter_upwards [(ladder_mono r).tendsto_atTop.eventually_ge_atTop (24*C*(d+6)*r)] with i hi
  let k := ladder r i
  have hv : 24*C*(d+6)*r ≤ (k+1)^3 := hi.trans ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))
  unfold credit quota
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ladder_skip r i) 2)).trans
  convert Nat.mul_le_mul_right (8*(k+1)^2) hv using 1 <;> unfold k <;> ring

lemma ladder_above (r x : ℕ) : ∃ i, x ≤ ladder r i ∧ ladder r i ≤ 2*x := by
  have he : ∃ i, x ≤ ladder r i := ((ladder_mono r).tendsto_atTop.eventually_ge_atTop x).exists
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  cases h : Nat.find he with
  | zero => simp [ladder]
  | succ j =>
    have := Nat.find_min he (show j < Nat.find he by omega)
    exact (ladder_skip r j).trans (by omega)

lemma lg_ceiling (j : ℕ) : 2^(lg j) ≤ 2*(j+2) := by
  have h : 0 < lg j := Nat.clog_pos (by decide) (by omega)
  have hh : 2^(lg j).pred < j+2 := Nat.pow_pred_clog_lt_self 2 (by omega)
  rw [← Nat.succ_pred_eq_of_pos h,pow_succ']
  exact Nat.mul_le_mul_left _ hh.le

lemma ladder_ratio (r i : ℕ) :
    4*2^(ladder r (i+1)) ≤ (ladder r (i+1)+2)^4*2^(ladder r i) := by
  let j := ladder r i
  let k := ladder r (i+1)
  have hj : j < k := ladder_mono r (Nat.lt_succ_self i)
  have he : 2^k = 2*2^(lg j/r)*2^j := by
    unfold k
    rw [ladder,pow_succ',pow_add]
    unfold j
    ring
  have h : 2^(lg j/r) ≤ 2*(k+2) :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self (lg j) r)).trans
      ((lg_ceiling j).trans (Nat.mul_le_mul_left _ (by omega)))
  have hv : 16 ≤ (k+2)^3 := (show 16 ≤ 3^3 by decide).trans (Nat.pow_le_pow_left (by omega) _)
  change 4*2^k ≤ (k+2)^4*2^j
  rw [he,show 4*(2*2^(lg j/r)*2^j)=8*2^(lg j/r)*2^j by ring]
  apply Nat.mul_le_mul_right
  linarith only [Nat.mul_le_mul_right (k+2) hv,h]

lemma leap {r : ℕ} (hr : 0 < r) (j : ℕ) :
    (2:ℝ)^(lg j/r) ≤ (2*((j:ℝ)+2))^(1/(r:ℝ)) := by
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity)
    (show 0 < (r:ℝ) by exact_mod_cast hr)).mp
  rw [← Real.rpow_mul (by positivity),one_div,inv_mul_cancel₀ (by positivity),
    Real.rpow_one,Real.rpow_natCast,← pow_mul]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_mul_le_self (lg j) r)).trans
    (lg_ceiling j)

lemma coarse {r i X : ℕ} {H : ℝ} (hr : 0 < r) (hx : 2 ≤ X) (hu : H ≤ X)
    (h₀ : (2:ℝ)^ladder r i < H) (h₁ : H ≤ (2:ℝ)^ladder r (i+1)) :
    H ≤ 16*(2:ℝ)^ladder r i * (Real.log X+2)^(1/(r:ℝ)) := by
  let j := ladder r i
  have h : 2^j < X := by exact_mod_cast h₀.trans_le hu
  have hj : j ≤ Nat.clog 2 (X+1) := by
    by_contra! hl
    have hh := (Nat.le_pow_clog (by decide : 1 < 2) (X+1)).trans
      (Nat.pow_le_pow_right (by decide) hl.le)
    omega
  have hj' : (j:ℝ) ≤ 4*Real.log X := (Nat.cast_le.mpr hj).trans (clog_upper hx)
  have hp : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have ht : 0 ≤ 1/(r:ℝ) := by positivity
  have hs : (8:ℝ)^(1/(r:ℝ)) ≤ 8 := (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 8) (show 1/(r:ℝ) ≤ 1 by rw [div_le_iff₀ (by positivity)];linarith)).trans_eq
    (Real.rpow_one _)
  have hl : 0 < Real.log X+2 := by linarith [Real.log_natCast_nonneg X]
  have ht' := (leap hr j).trans (Real.rpow_le_rpow (by positivity)
    (show 2*((j:ℝ)+2) ≤ 8*(Real.log X+2) by linarith) ht)
  rw [Real.mul_rpow (by norm_num) hl.le] at ht'
  have hh := ht'.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  apply h₁.trans
  rw [ladder,pow_succ',pow_add]
  change 2*((2:ℝ)^j*2^(lg j/r)) ≤ 16*2^j * (Real.log X+2)^(1/(r:ℝ))
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^j)]

end SidonBanks
