module

public import ThinPrimes.Splitting

/-! Interval indexing and estimates for every cell of the binary partition. -/

@[expose] public section

open Finset Real Filter
open scoped Classical
noncomputable section
namespace ThinPrimes

def zone (M : ℕ) := (range (4*M+1)).filter fun n =>
  Even n ∧ 5*M ≤ 2*n ∧ 2*n ≤ 7*M
def endpoints (M : ℕ) := (Ioc M (2*M)).filter Nat.Prime
def pairs (M n : ℕ) := rows (endpoints M) n
def zoomX (M : ℕ) := 4*(M:ℝ)

lemma zoom_top : Tendsto zoomX atTop atTop :=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ) < 4)

lemma endpoints_size {M : ℕ} (hm : 4 ≤ M) :
    ((endpoints M).card:ℝ)*log (zoomX M) ≤ 4*zoomX M := by
  have hp : 0 < zoomX M := by unfold zoomX; positivity
  have hs : endpoints M ⊆ (Ioc 0 ⌊zoomX M⌋₊).filter Nat.Prime := by
    intro p hh
    obtain ⟨hi,h⟩ := mem_filter.mp hh
    have hu := (mem_Ioc.mp hi).2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.pos,
      Nat.le_floor (by unfold zoomX; exact_mod_cast (by omega : p ≤ 4*M))⟩,h⟩
  have hb : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have ht := (Chebyshev.theta_le_log4_mul_x hp.le).trans
    (mul_le_mul_of_nonneg_right hb hp.le)
  apply le_trans _ (show 2*Chebyshev.theta (zoomX M) ≤ 4*zoomX M by linarith)
  rw [Chebyshev.theta,← nsmul_eq_mul,← sum_const,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
    mul_nonneg (by norm_num) (Real.log_natCast_nonneg p)))
  apply sum_le_sum
  intro p hh
  have h1 := (mem_Ioc.mp (mem_filter.mp hh).1).1
  have h2 : zoomX M ≤ (p:ℝ)^2 := by
    unfold zoomX
    exact_mod_cast (by nlinarith : 4*M ≤ p^2)
  apply (log_le_log hp h2).trans
  rw [log_pow]
  norm_num

lemma log_control {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n:ℝ) ≤ 2*Real.log n := by
  have h := Real.log_le_log (show (0:ℝ) < (2:ℝ)^(Nat.log 2 n) by positivity)
    (show (2:ℝ)^(Nat.log 2 n) ≤ n by exact_mod_cast Nat.pow_log_le_self 2 hn.ne')
  rw [Real.log_pow] at h
  linarith only [h,mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))]

lemma level_exists {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∃ d : ℕ, 2048*4^d * (log X)^3 ≤ c*X ∧
      c*X ≤ 8192*4^d*(log X)^3 := by
  have h := (isLittleO_log_rpow_rpow_atTop (↑(3:ℕ):ℝ) (by norm_num : (0:ℝ)<1)).bound
    (show 0 < c/2048 by positivity)
  filter_upwards [h,eventually_gt_atTop 1] with X hh hx
  have hl := log_pos hx
  have hx' : 0 < X := by linarith
  change ‖log X ^ (↑(3:ℕ):ℝ)‖ ≤ c/2048 * ‖X^(1:ℝ)‖ at hh
  rw [rpow_natCast,rpow_one,norm_of_nonneg (by positivity),norm_of_nonneg hx'.le] at hh
  have hu : 1 ≤ c*X/(2048*(log X)^3) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨d,hd,ht⟩ := exists_nat_pow_near hu (by norm_num : (1:ℝ)<4)
  rw [le_div_iff₀ (by positivity)] at hd
  rw [div_lt_iff₀ (by positivity),pow_succ] at ht
  exact ⟨d,by linarith,by linarith⟩

lemma eligible {M n : ℕ} (hM : 65536 ≤ M) (hn : n ∈ zone M) :
    65536 ≤ n ∧ endpoints M ⊆ pool n ∧ n ≤ 4*M := by
  obtain ⟨_,_,hl,hu⟩ := mem_filter.mp hn
  refine ⟨by omega,?_,by omega⟩
  intro p hp
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  have := mem_Ioc.mp hi
  exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),hp⟩

lemma many_groups {d b : ℕ} {X c : ℝ} (hl : 1 ≤ log X)
    (hd : c*X ≤ 8192*4^d*log X^3) (hb : 2^d ≤ 2*b) :
    c/32768 * X ≤ (b:ℝ)^2 * log X^3 := by
  have ht : (2:ℝ)^d ≤ 2*b := by exact_mod_cast hb
  have hh := pow_le_pow_left₀ (by positivity) ht 2
  rw [← pow_mul,mul_comm d,pow_mul] at hh
  have he : (4:ℝ)^d ≤ 4*b^2 := by rw [mul_pow] at hh; norm_num at hh;exact hh
  linarith only [hd,mul_le_mul_of_nonneg_right he (pow_nonneg (by linarith : 0 ≤ log X) 3)]

lemma fiber_card (P : Finset ℕ) (m : ℕ) :
    ((P ×ˢ P).filter (fun p => p.1+p.2=m)).card = (rows P m).card := by
  apply card_bij (fun z _ => z.1)
  · intro z hz
    obtain ⟨h,e⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_product.mp h).1,z.2,(mem_product.mp h).2,e⟩
  · intro z hz w hw h
    have ht := (mem_filter.mp hz).2
    have hu := (mem_filter.mp hw).2
    change z.1=w.1 at h
    exact Prod.ext h (by omega)
  intro p hp
  obtain ⟨ha,q,hb,he⟩ := mem_filter.mp hp
  exact ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,he⟩,rfl⟩

lemma rows_sq {P I : Finset ℕ} (hs : ∀ p ∈ P, ∀ q ∈ P, p+q ∈ I) :
    ∑ m ∈ I, (rows P m).card = P.card^2 := by
  have hu : (↑(P ×ˢ P : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo (fun z => z.1+z.2) (I:Set ℕ) :=
    fun z h => hs z.1 (mem_product.mp h).1 z.2 (mem_product.mp h).2
  have he := card_eq_sum_card_fiberwise hu
  simp only [card_product,fiber_card] at he
  rw [sq]
  exact he.symm

def serial (M n : ℕ) := n^2+M

def catalog : Family.Grid where
  aim := Nat.sqrt
  base j := endpoints (j-(Nat.sqrt j)^2) ∩ pool j
  ok _ := inter_subset_right

def localClass (M d i : ℕ) :=
  (endpoints M).filter (· ∈ Family.node catalog Set.univ d i)

lemma read_serial {M n : ℕ} (hl : 65536 ≤ M) (hh : 2*M < n) :
    catalog.aim (serial M n) = n ∧ catalog.base (serial M n) = endpoints M := by
  have ht : Nat.sqrt (serial M n) = n := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by unfold serial;nlinarith))
    exact Nat.le_sqrt.mpr (by unfold serial;nlinarith)
  refine ⟨ht,?_⟩
  change endpoints (serial M n - (Nat.sqrt (serial M n))^2) ∩ pool (serial M n) = _
  rw [ht,serial,Nat.add_sub_cancel_left]
  apply inter_eq_left.mpr
  intro p hp
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  have := mem_Ioc.mp hi
  exact mem_filter.mpr ⟨mem_Ico.mpr (by constructor <;> nlinarith),hp⟩

lemma extract_card {M n : ℕ} (hl : 65536 ≤ M) (hh : 2*M < n) (d i : ℕ) :
    Family.stockSize catalog Set.univ (serial M n) = (lefts (endpoints M) n).card ∧
    Family.amount catalog Set.univ d i (serial M n) = (lefts (localClass M d i) n).card := by
  obtain ⟨ha,hb⟩ := read_serial hl hh
  simp [Family.amount,Family.stockSize,Family.inlet,ha,hb,localClass]

lemma interval_log {M n : ℕ} (hM : 65536 ≤ M) (hn : n ∈ Ioc (2*M) (4*M)) :
    65536 ≤ serial M n ∧ (Nat.log 2 (serial M n):ℝ) ≤ 6*log (zoomX M) ∧
      Nat.log 2 n ≤ Nat.log 2 (serial M n) := by
  have hn' := mem_Ioc.mp hn
  have hz : n ≤ serial M n := by unfold serial;nlinarith
  have hl : 65536 ≤ serial M n := by omega
  refine ⟨hl,?_,Nat.log_mono_right hz⟩
  have hu : serial M n ≤ (4*M)^3 := by
    have h₁ := Nat.pow_le_pow_left hn'.2 2
    unfold serial
    nlinarith [Nat.mul_le_mul_right (M^2) hM,Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) M]
  have hp : 0 < serial M n := by omega
  have hx : 0 < zoomX M := by unfold zoomX;positivity
  have ht := log_le_log (show (0:ℝ) < serial M n by positivity)
    (show (serial M n:ℝ) ≤ (zoomX M)^3 by unfold zoomX;exact_mod_cast hu)
  rw [log_pow] at ht
  push_cast at ht
  linarith only [log_control hp,ht]

lemma serial_upper  (d i : ℕ) {m : ℕ} (hm : 65536 ≤ m) :
    4^d*Family.amount catalog Set.univ d i m ≤ 2*Family.stockSize catalog Set.univ m + 72*4^d*Nat.log 2 m := by
  have hh := le_trans (le_abs_self _) (Family.discrepancy catalog Set.univ d i hm)
  have h : (2:ℝ)^d * √(Family.amount catalog Set.univ d i m:ℝ) ≤
      √(Family.stockSize catalog Set.univ m:ℝ) + 6*2^d*√(Nat.log 2 m:ℝ) := by
    linarith only [hh,sqrt_nonneg (Nat.log 2 m:ℝ)]
  have hx := pow_le_pow_left₀ (by positivity) h 2
  have hh' (x y : ℝ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by nlinarith [sq_nonneg (x-y)]
  have hz := hx.trans (hh' _ _)
  have hp : ((2:ℝ)^d)^2 = 4^d := by rw [← pow_mul,mul_comm,pow_mul];norm_num
  rw [mul_pow,mul_pow (6*2^d),mul_pow 6,hp,sq_sqrt (by positivity),
    sq_sqrt (by positivity),sq_sqrt (by positivity)] at hz
  norm_num at hz
  have hs : (4:ℝ)^d * Family.amount catalog Set.univ d i m ≤ 2*Family.stockSize catalog Set.univ m + 72*4^d*Nat.log 2 m := by linarith only [hz]
  exact_mod_cast hs

lemma catalog_control {M : ℕ} (hM : 65536 ≤ M) {I : Finset ℕ}
    (hs : ∀ p ∈ endpoints M, ∀ q ∈ endpoints M, p+q ∈ I)
    (hi : ∀ m ∈ I, m ∈ Ioc (2*M) (4*M))
    (d i : ℕ) :
    4^d * (localClass M d i).card^2 ≤ 4*(endpoints M).card^2 +
      4^d * ∑ m ∈ I, (144*Nat.log 2 (serial M m)+1) := by
  let Q := localClass M d i
  have hu : Q ⊆ endpoints M := filter_subset _ _
  have hh := rows_sq (P:=Q) (I:=I) (fun p ha q hb => hs p (hu ha) q (hu hb))
  change 4^d * Q.card^2 ≤ _
  rw [← hh,← rows_sq hs,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro m h
  have hm := (interval_log hM (hi m h)).1
  have ht := serial_upper d i hm
  obtain ⟨h₃,h₄⟩ := extract_card hM (mem_Ioc.mp (hi m h)).1 d i
  rw [h₃,h₄] at ht
  have h₁ : (lefts (endpoints M) m).card ≤ (rows (endpoints M) m).card := card_filter_le _ _
  have h₂ : (rows Q m).card ≤ 2*(lefts Q m).card+1 := by have := lefts_count Q m;omega
  change 4^d*(lefts Q m).card ≤ _ at ht
  linarith only [ht,h₁,Nat.mul_le_mul_left (4^d) h₂]

lemma index_weight {M : ℕ} (hM : 65536 ≤ M) (hl : 1 ≤ log (zoomX M)) :
    ((∑ m ∈ Ioc (2*M) (4*M), (144*Nat.log 2 (serial M m)+1) : ℕ):ℝ) ≤
    865 * zoomX M * log (zoomX M) := by
  rw [Nat.cast_sum]
  apply le_trans (b:=∑ _ ∈ Ioc (2*M) (4*M), 865*log (zoomX M))
  · apply sum_le_sum
    intro m hm
    have hu := (interval_log hM hm).2.1
    push_cast
    linarith
  rw [sum_const,Nat.card_Ioc,nsmul_eq_mul]
  have hn : ((4*M-2*M : ℕ):ℝ) ≤ zoomX M := by
    rw [zoomX]
    exact_mod_cast Nat.sub_le (4*M) (2*M)
  linarith only [mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ log (zoomX M))]

lemma all_sizes {M d : ℕ} {c : ℝ} (hc : 0 < c) (hM : 65536 ≤ M)
    (hl : 1 ≤ log (zoomX M)) (hd : c*zoomX M ≤ 8192*4^d*log (zoomX M)^3) (i : ℕ) :
    ((localClass M d i).card:ℝ)^2 ≤ (524288/c+865)*zoomX M*log (zoomX M) := by
  have hs (p : ℕ) (hp : p ∈ endpoints M) (q : ℕ) (hq : q ∈ endpoints M) :
      p+q ∈ Ioc (2*M) (4*M) := by
    have := mem_Ioc.mp (mem_filter.mp hp).1
    have := mem_Ioc.mp (mem_filter.mp hq).1
    exact mem_Ioc.mpr (by omega)
  have ht := catalog_control hM hs (fun _ hm => hm) d i
  let X := zoomX M
  have hx : 0 < X := by unfold X zoomX;positivity
  have hlog : 0 < log X := by unfold X;linarith
  have hh := pow_le_pow_left₀ (by positivity) (endpoints_size (by omega : 4 ≤ M)) 2
  rw [mul_pow,mul_pow] at hh
  have hv : 4*((endpoints M).card:ℝ)^2 ≤ 4^d*(524288/c*X*log X) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < c*X)
    change c*X ≤ 8192*4^d*log X^3 at hd
    change ((endpoints M).card:ℝ)^2*log X^2 ≤ 4^2*X^2 at hh
    calc
      _ ≤ 4*((endpoints M).card:ℝ)^2*(8192*4^d*log X^3) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ 524288*4^d*X^2*log X := by
        linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (4:ℝ)^d*log X)]
      _ = _ := by field_simp
  have ht' := (Nat.cast_le (α:=ℝ)).mpr ht
  push_cast at ht'
  have hj := index_weight hM hl
  push_cast at hj
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^d)
  unfold X at hv
  linarith only [hv,ht',mul_le_mul_of_nonneg_left hj (by positivity : (0:ℝ) ≤ 4^d)]

lemma indexed_lower {c X : ℝ} {d p r k : ℕ} (hl : 1 ≤ log X)
    (hc : 2048*4^d*log X^3 ≤ c*X)
    (hr : c*X ≤ p*log X^2) (hp : p/2 ≤ r) (hk : (k:ℝ) ≤ 6*log X) :
    144*4^d*k ≤ r := by
  have ht : 0 < log X := by linarith
  have hz : 2048*4^d*log X ≤ (p:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < log X^2 by positivity)
    linarith only [hc,hr]
  have h₁ : (1:ℝ) ≤ 4^d*log X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hl
  have h₂ : (p:ℝ) ≤ 2*r+1 := by exact_mod_cast (show p ≤ 2*r+1 by omega)
  have ha : (144:ℝ)*4^d*k ≤ r := by
    linarith only [hz,h₁,h₂,mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (4:ℝ)^d)]
  exact_mod_cast ha

lemma indexed_cover {c : ℝ} {M n d : ℕ} (hM : 65536 ≤ M) (hn : n ∈ zone M)
    (hl : 1 ≤ log (zoomX M))
    (hc : 2048*4^d*log (zoomX M)^3 ≤ c*zoomX M)
    (hr : c*zoomX M ≤ (pairs M n).card*log (zoomX M)^2)
    (i : ℕ) : 36 * Nat.log 2 n ≤ (lefts (localClass M d i) n).card := by
  have hh : n ∈ Ioc (2*M) (4*M) := by
    have ht := (mem_filter.mp hn).2.2
    exact mem_Ioc.mpr (by omega)
  obtain ⟨hj,hk,ht⟩ := interval_log hM hh
  have hr' := lefts_count (endpoints M) n
  have ha := indexed_lower hl hc hr hr' hk
  obtain ⟨hw,hv⟩ := extract_card hM (mem_Ioc.mp hh).1 d i
  rw [← hw] at ha
  have hs := (Family.all_classes catalog Set.univ hj ha i).1
  rw [hv] at hs
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*4^d by positivity)
  linarith only [ha,hs,Nat.mul_le_mul_left (144*4^d) ht]

def palette (d i : ℕ) : Set ℕ := {p | p.Prime ∧ p ∈ Family.node catalog Set.univ d i}
def sectionOf (A : ℕ → ℕ → Set ℕ) (M d i : ℕ) :=
  (Ioc M (2*M)).filter (fun p => p ∈ A d i)

lemma section_mem {A : ℕ → ℕ → Set ℕ} {M d i p : ℕ} :
    p ∈ sectionOf A M d i ↔ p ∈ Ioc M (2*M) ∧ p ∈ A d i := by
  exact Finset.mem_filter

lemma palette_section (M d i : ℕ) :
    sectionOf palette M d i = localClass M d i := by
  ext p
  rw [section_mem]
  simp only [localClass,mem_filter,palette,Set.mem_ofPred_eq,endpoints,and_assoc]

def Hierarchy (A : ℕ → ℕ → Set ℕ) : Prop :=
  (∀ d i, ∀ p ∈ A d i, Nat.Prime p) ∧
  (∀ d p, Nat.Prime p → ∃! i, i < 2^d ∧ p ∈ A d i) ∧
  ∀ d i, A (d+1) i ⊆ A d (i/2)

lemma hierarchy : Hierarchy palette := by
  refine ⟨fun _ _ _ h => h.1,?_,fun d i p hp => ?_⟩
  · intro d p hp
    obtain ⟨i,⟨hi,hh⟩,hu⟩ := Family.partition catalog Set.univ d p (Set.mem_univ _)
    exact ⟨i,⟨hi,hp,hh⟩,fun j hj => hu j ⟨hj.1,hj.2.2⟩⟩
  have he : p ∈ Family.node catalog Set.univ (d+1) i := hp.2
  rw [Family.node] at he
  exact ⟨hp.1,he.1⟩

end ThinPrimes
