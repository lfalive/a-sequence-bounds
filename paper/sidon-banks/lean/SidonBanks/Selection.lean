module

public import Mathlib

/-! # A weighted covering procedure with Sidon constraints

The pool and the requests are finite at each step. Only the final union is infinite. -/

@[expose] public section

open Finset Real Filter
open scoped Classical
set_option maxHeartbeats 600000
noncomputable section
namespace SidonBanks

def Sidon (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d

def forbidden (S : Finset ℕ) :=
  ((S ×ˢ S) ×ˢ S).image (fun t => t.1.1+t.1.2-t.2) ∪
    (S ×ˢ S).image (fun t => (t.1+t.2)/2) ∪ S

theorem forbidden_size (S : Finset ℕ) :
    (forbidden S).card ≤ S.card^3 + S.card^2 + S.card := by
  unfold forbidden
  refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (card_union_le _ _).trans ?_
  have h := Nat.add_le_add
    (card_image_le (s:=((S ×ˢ S) ×ˢ S)) (f:=fun t => t.1.1+t.1.2-t.2))
    (card_image_le (s:=S ×ˢ S) (f:=fun t => (t.1+t.2)/2))
  rw [card_product,card_product] at h
  rw [pow_succ,sq]; exact h

theorem insert_sidon {S : Finset ℕ} (h : Sidon ↑S) {x : ℕ} (hx : x ∉ forbidden S) :
    Sidon (↑(insert x S) : Set ℕ) := by
  have h1 (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (c : ℕ) (hc : c ∈ S) :
      x+c ≠ a+b := by
    intro he
    exact hx (mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨((a,b),c),mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hc⟩,by change a+b-c=x;omega⟩)))
  have h2 (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) : x+x ≠ a+b := by
    intro he
    exact hx (mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,by change (a+b)/2=x;omega⟩)))
  intro a ha b hb c hc d hd he
  simp only [mem_coe,mem_insert] at ha hb hc hd
  rcases ha with rfl|ha <;> rcases hb with rfl|hb <;>
    rcases hc with rfl|hc <;> rcases hd with rfl|hd <;> try omega
  · exact (h2 _ hc _ hd he).elim
  · exact (h1 _ hc _ hd _ hb he).elim
  · have := h1 _ hc _ hd _ ha;omega
  · exact (h2 _ ha _ hb he.symm).elim
  · exact (h1 _ ha _ hb _ hd he.symm).elim
  · have := h1 _ ha _ hb _ hc;omega
  exact h _ ha _ hb _ hc _ hd he

section
variable (R : ℕ → Finset ℕ)

def Supply (P U : Finset ℕ) (b M : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card ≤ M → ∀ n ∈ U,
    0 < (P \ forbidden S).card ∧ (P \ forbidden S).card ≤ b*((R n) ∩ (P \ forbidden S)).card

/-- A positive integer debt for each target with fewer than L distinct hits. -/
def debt (L : ℕ) (S : Finset ℕ) (n : ℕ) : ℕ :=
  2^(L - ((R n) ∩ S).card) - 1

def potential (L : ℕ) (U S : Finset ℕ) : ℕ := ∑ n ∈ U, debt R L S n

lemma debt_zero (L : ℕ) (S : Finset ℕ) (n : ℕ) :
    debt R L S n = 0 ↔ L ≤ ((R n) ∩ S).card := by
  unfold debt
  constructor
  · intro h
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ L - ((R n) ∩ S).card by omega)
    omega
  · intro h
    simp [Nat.sub_eq_zero_of_le h]

lemma debt_step {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) (L n : ℕ) :
    (if p ∈ R n then debt R L S n else 0) + 2 * debt R L (insert p S) n ≤
      2 * debt R L S n := by
  by_cases h : p ∈ R n
  · have he : R n ∩ insert p S = insert p (R n ∩ S) := by
      ext x
      by_cases hx : x = p
      · simp [hx,h]
      simp [hx]
    rw [ite_eq_left h]
    unfold debt
    rw [he,card_insert_of_notMem (by simp [hp])]
    by_cases hl : L ≤ (R n ∩ S).card
    · simp [Nat.sub_eq_zero_of_le hl,Nat.sub_eq_zero_of_le (Nat.le_succ_of_le hl)]
    rw [show L - (R n ∩ S).card = (L - ((R n ∩ S).card+1))+1 by omega,pow_succ]
    omega
  have he : R n ∩ insert p S = R n ∩ S := by
    ext x
    by_cases hx : x = p
    · simp [hx,h]
    simp [hx]
  simp [debt,h,he]

lemma descend {D U S : Finset ℕ} {b L : ℕ}
    (hd : 0 < D.card) (hs : ∀ p ∈ D, p ∉ S)
    (h : ∀ n ∈ U, D.card ≤ b*((R n) ∩ D).card) :
    ∃ p ∈ D, potential R L U S + 2*b * potential R L U (insert p S) ≤
      2*b * potential R L U S := by
  let w := debt R L S
  let g := fun p => ∑ n ∈ U, if p ∈ R n then w n else 0
  obtain ⟨p,hp,hm⟩ := exists_max_image D g (card_pos.mp hd)
  have hg : potential R L U S ≤ b*g p := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      _ = ∑ n ∈ U, D.card * w n := by rw [← mul_sum]; rfl
      _ ≤ ∑ n ∈ U, (b*(R n ∩ D).card) * w n :=
        sum_le_sum fun n hn => Nat.mul_le_mul_right _ (h n hn)
      _ = b * ∑ q ∈ D, g q := by
        unfold g
        rw [sum_comm,mul_sum]
        apply sum_congr rfl
        intro n _
        have he : D.filter (fun q => q ∈ R n) = R n ∩ D := by ext; simp [and_comm]
        rw [← sum_filter,he,sum_const,nsmul_eq_mul,Nat.cast_id,mul_assoc]
      _ ≤ b * ∑ _ ∈ D, g p := Nat.mul_le_mul_left _ (sum_le_sum hm)
      _ = _ := by simp [mul_left_comm]
  have ht : g p + 2 * potential R L U (insert p S) ≤ 2 * potential R L U S := by
    unfold g potential
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun n _ => debt_step R (hs p hp) L n
  refine ⟨p,hp,?_⟩
  linarith only [hg,Nat.mul_le_mul_left b ht]

lemma potential_half_steps {b i M L : ℕ} {S P U : Finset ℕ} (h : Supply R P U b M)
    (hs : Sidon ↑S) (hl : S.card + i ≤ M) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T ⊆ S ∪ P ∧ Sidon ↑T ∧ T.card ≤ S.card+i ∧
      (2*potential R L U T ≤ potential R L U S ∨
        i*potential R L U S + 4*b*potential R L U T ≤ 4*b*potential R L U S) := by
  induction i with
  | zero =>
    exact ⟨S,Subset.rfl,subset_union_left,hs,by omega,Or.inr (by simp)⟩
  | succ i ih =>
    obtain ⟨T,hst,htp,ht,hsize,hc⟩ := ih (by omega)
    by_cases hcut : 2*potential R L U T ≤ potential R L U S
    · exact ⟨T,hst,htp,ht,by omega,Or.inl hcut⟩
    have hu : U.Nonempty := by
      by_contra! h0
      simp [h0,potential] at hcut
    obtain ⟨n,hn⟩ := hu
    have hr := h T (by omega)
    obtain ⟨p,hp,hgain⟩ := descend R (L:=L) (S:=T) (b:=b) (hr n hn).1
      (fun _ hx ht' => (mem_sdiff.mp hx).2 (mem_union_right _ ht')) (fun v hv => (hr v hv).2)
    obtain ⟨hpp,hpf⟩ := mem_sdiff.mp hp
    have hi : T ⊆ insert p T := subset_insert _ _
    refine ⟨insert p T,hst.trans hi,insert_subset (mem_union_right _ hpp) htp,
      insert_sidon ht hpf,(card_insert_le _ _).trans (by omega),Or.inr ?_⟩
    rw [Nat.succ_mul]
    linarith only [hc.resolve_left hcut,hgain,hcut]

lemma weighted_halves {b j M L : ℕ} {S P U : Finset ℕ} (h : Supply R P U b M)
    (hb : 0 < b) (hs : Sidon ↑S) (hl : S.card + j*(2*b) ≤ M) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T ⊆ S ∪ P ∧ Sidon ↑T ∧ T.card ≤ S.card+j*(2*b) ∧
      2^j * potential R L U T ≤ potential R L U S := by
  induction j with
  | zero => exact ⟨S,Subset.rfl,subset_union_left,hs,by simp,by simp⟩
  | succ j ih =>
    rw [Nat.succ_mul] at hl
    obtain ⟨T,hst,htp,ht,hsize,hre⟩ := ih (by omega)
    obtain ⟨W,htw,hwp,hw,hsize',hhalf⟩ := potential_half_steps R (L:=L) (i:=2*b) h ht (by omega)
    have hh : 2*potential R L U W ≤ potential R L U T := by
      rcases hhalf with hh|hh
      · exact hh
      apply Nat.le_of_mul_le_mul_left _ hb
      linarith
    refine ⟨W,hst.trans htw,hwp.trans (union_subset htp subset_union_right),hw,?_,?_⟩
    · rw [Nat.succ_mul];omega
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ hh).trans hre

end

def quota (k : ℕ) := 8*k^5
def cost (k : ℕ) := Nat.sqrt (2^k)+1 + (quota (k+1))^3 + (quota (k+1))^2 + quota (k+1)

def choices (k : ℕ) := (range (2^k+1)).filter fun p => p.Prime ∧ Nat.sqrt (2^k) < p

def State (M : ℕ → ℕ) (k : ℕ) (S : Finset ℕ) :=
  Sidon ↑S ∧ S.card ≤ M k ∧ ∀ p ∈ S, p.Prime

lemma exponential (C d : ℕ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, C*k^d ≤ 2^k := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) d
    (by norm_num : (1:ℝ) < 2)).bound (show (0:ℝ) < 1 / C by positivity)
  filter_upwards [h] with k hk
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity),one_div,← div_eq_inv_mul,
    le_div_iff₀ (by positivity),mul_comm] at hk
  exact_mod_cast hk

theorem cost_small : ∀ᶠ k : ℕ in atTop, 2*k^3*cost k ≤ 2^k := by
  filter_upwards [exponential 16 6 (by decide),exponential (16*256^3) 18 (by decide),
    eventually_ge_atTop 1] with k he hf hk
  have hs : 4*k^3 ≤ Nat.sqrt (2^k) := by
    rw [Nat.le_sqrt]
    convert he using 1
    ring
  have h0 : 4*k^3*Nat.sqrt (2^k) ≤ 2^k :=
    (Nat.mul_le_mul_right _ hs).trans (Nat.sqrt_le _)
  let q := quota (k+1)
  have h1 : 1 ≤ q := by unfold q quota; exact Nat.succ_le_of_lt (by positivity)
  have h2 : q ≤ 256*k^5 := by
    have := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega : k+1 ≤ 2*k) 5)
    exact this.trans_eq (by ring)
  have h3 : 1+q^3+q^2+q ≤ 4*q^3 := by
    have h31 := Nat.pow_le_pow_right h1 (by decide : 2 ≤ 3)
    have h32 := Nat.pow_le_pow_right h1 (by decide : 1 ≤ 3)
    rw [pow_one] at h32
    omega
  have h4 : 4*k^3*(1+q^3+q^2+q) ≤ 2^k := by
    calc
      _ ≤ 4*k^3*(4*(256*k^5)^3) := Nat.mul_le_mul_left _ (h3.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 3)))
      _ = 16*256^3*k^18 := by ring
      _ ≤ _ := hf
  change 2*k^3*(Nat.sqrt (2^k)+1+q^3+q^2+q) ≤ 2^k
  linarith

lemma count_large :
    ∀ᶠ X : ℕ in atTop, (((3*X).primesLE.card:ℝ) * log X) ≤ 6*X := by
  have t : Tendsto (fun X : ℕ => ((3*X:ℕ):ℝ)) atTop atTop :=
    tendsto_atTop_mono (f:=fun X : ℕ => (X:ℝ))
      (fun X => by exact_mod_cast (show X ≤ 3*X by omega)) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,t.eventually
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1/2 by norm_num))] with X hx h
  have le : (X:ℝ) ≤ ((3*X:ℕ):ℝ) := by exact_mod_cast (show X ≤ 3*X by omega)
  have xp : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  rw [Nat.floor_natCast,le_div_iff₀ (log_pos (lt_of_lt_of_le xp le))] at h
  rw [Nat.primesLE_card_eq_primeCounting]
  apply (mul_le_mul_of_nonneg_left (log_le_log (by linarith) le) (Nat.cast_nonneg _)).trans
  apply h.trans
  have hf : log 4 ≤ (3:ℝ)/2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_two_lt_d9]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg X)]

def Room := ∀ᶠ k : ℕ in atTop, k * (choices k).card ≤ 12*2^k

theorem prime_pool : Room := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually count_large] with k hk
  have hsub : choices k ⊆ (3*2^k).primesLE := by
    intro p hp
    obtain ⟨hp,hr,_⟩ := mem_filter.mp hp
    have := mem_range.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,hr⟩
  change ((((3*2^k:ℕ).primesLE.card:ℝ) * log ((2^k:ℕ):ℝ))) ≤ 6*((2^k:ℕ):ℝ) at hk
  push_cast at hk
  rw [log_pow] at hk
  have hl : (1:ℝ) ≤ 2*log 2 := by linarith [log_two_gt_d9]
  have hs : ((choices k).card:ℝ) ≤ (3*2^k:ℕ).primesLE.card := Nat.cast_le.mpr (card_le_card hsub)
  have hb : (k:ℝ)*(choices k).card ≤ 12*(2:ℝ)^k := by
    calc
      _ ≤ (k:ℝ)*(3*2^k:ℕ).primesLE.card := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (k:ℝ)*(3*2^k:ℕ).primesLE.card * (2*log 2) := le_mul_of_one_le_right (by positivity) hl
      _ ≤ _ := by linarith
  exact_mod_cast hb

end SidonBanks
