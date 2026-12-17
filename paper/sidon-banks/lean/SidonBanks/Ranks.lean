module

public import SidonBanks.Heights

/-! # Order the available requests by their accumulated weight

Each integer unit of weight is assigned a different rank. A harmonic sum then
pays for an estimate valid simultaneously at every cutoff. -/

@[expose] public section

open Finset Real Filter
open scoped Classical
set_option maxHeartbeats 600000
noncomputable section
namespace SidonBanks

section

def front (E : Finset ℕ) (X : ℕ) := E.filter (· ≤ X)

def cum (E : Finset ℕ) (v : ℕ → ℕ) (X : ℕ) := ∑ n ∈ front E X, v n

lemma front_inc (E : Finset ℕ) {x y : ℕ} (h : x ≤ y) : front E x ⊆ front E y := by
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.trans h⟩

lemma cum_inc (E : Finset ℕ) (v : ℕ → ℕ) : Monotone (cum E v) :=
  fun _ _ h => sum_le_sum_of_subset (front_inc E h)

variable {E : Finset ℕ} {v : ℕ → ℕ}

lemma cum_ge {x : ℕ} (hx : x ∈ E) : v x ≤ cum E v x :=
  single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hx,le_rfl⟩)

lemma cum_gap {x y : ℕ} (hy : y ∈ E) (h : x < y) :
    cum E v x + v y ≤ cum E v y := by
  have hn : y ∉ front E x := fun hh => h.not_ge (mem_filter.mp hh).2
  unfold cum
  rw [Nat.add_comm,← sum_insert hn]
  exact sum_le_sum_of_subset (insert_subset (mem_filter.mpr ⟨hy,le_rfl⟩) (front_inc E h.le))

lemma harmonic_rank {k : ℕ} (hu : ∑ n ∈ E, v n ≤ 2^(2*k)) :
    ∑ n ∈ E, (2^(2*k) / cum E v n + 1)*v n ≤ (2*k+2)*2^(2*k) := by
  let N := 2^(2*k)
  let U := E.sigma (fun n => range (v n))
  let f (a : (i : ℕ) × ℕ) := cum E v a.1 - a.2
  have h (a) (ha : a ∈ U) : a.1 ∈ E ∧ a.2 < v a.1 ∧ v a.1 ≤ cum E v a.1 := by
    obtain ⟨hn,ht⟩ := mem_sigma.mp ha
    exact ⟨hn,mem_range.mp ht,cum_ge hn⟩
  have hi : Set.InjOn f U := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    have h₁ := h _ hx
    have h₂ := h _ hy
    change x ∈ E ∧ i < v x ∧ v x ≤ cum E v x at h₁
    change y ∈ E ∧ j < v y ∧ v y ≤ cum E v y at h₂
    change cum E v x - i = cum E v y - j at he
    rcases lt_trichotomy x y with h|h|h
    · have := cum_gap (v:=v) h₂.1 h;omega
    · subst y
      rw [show i=j by omega]
    have := cum_gap (v:=v) h₁.1 h;omega
  have ht : U.image f ⊆ Icc 1 N := by
    intro i hi'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi'
    have hh := h _ ha
    have hl : cum E v a.1 ≤ N := (sum_le_sum_of_subset (filter_subset ..)).trans hu
    unfold f; rw [mem_Icc];omega
  have hh := copy_upper (k:=k) ht
  rw [copy_count,sum_image hi] at hh
  apply le_trans _ hh
  have hs : (∑ n ∈ E, (N / cum E v n + 1)*v n) = ∑ a ∈ U, (N / cum E v a.1 + 1) := by
    unfold U
    rw [sum_sigma]
    simp [Nat.mul_comm]
  rw [hs]
  apply sum_le_sum
  intro a ha
  have hv := h _ ha
  exact Nat.add_le_add_right (Nat.div_le_div_left (Nat.sub_le ..)
    (show 0 < cum E v a.1 - a.2 by omega)) _

def batch (N : ℕ) (E : Finset ℕ) (v : ℕ → ℕ) :=
  (E.sigma fun n => range (N / cum E v n+1)).image (fun x => Nat.pair x.1 x.2)

lemma batch_sum (N k L : ℕ) (E S : Finset ℕ) (v : ℕ → ℕ) :
    potential (copyReps k) L (batch N E v) S =
      ∑ n ∈ E, (N / cum E v n+1)*debt (bankReps k) L S n := by
  unfold potential batch
  rw [sum_image (by
      rintro ⟨n,i⟩ _ ⟨m,j⟩ _ h
      obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp h
      rfl),sum_sigma]
  simp [debt,copyReps]

lemma batch_supply {m C k N : ℕ} (he : E ⊆ requests C k)
    (h : Supply (bankReps k) (choices k) (requests C k) (24*C*k) m) :
    Supply (copyReps k) (choices k) (batch N E v) (24*C*k) m := by
  intro S hs i hi
  obtain ⟨⟨n,j⟩,hj,rfl⟩ := mem_image.mp hi
  simpa [copyReps] using h S hs n (he (mem_sigma.mp hj).1)

end

def active (C k : ℕ) := (requests C k).filter fun n => 2^k ≤ n ∧ Even n

def charge (k : ℕ) (S : Finset ℕ) (n : ℕ) := debt (bankReps k) (2*k) S n + 1

lemma charge_eq (k : ℕ) (S : Finset ℕ) (n : ℕ) :
    charge k S n = 2^(2*k-((bankReps k n) ∩ S).card) :=
  by unfold charge debt; exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

lemma start_bound {C k : ℕ} (S : Finset ℕ) :
    ∑ n ∈ active C k, charge k S n ≤ 2^(2*(2*k)) := by
  apply le_trans (sum_le_sum (s:=active C k) (f:=charge k S)
    (g:=fun _ => 2^(2*k)) (fun n _ => by
      rw [charge_eq];exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))
  rw [sum_const,smul_eq_mul,two_mul (2*k),pow_add]
  apply Nat.mul_le_mul_right
  exact (card_filter_le _ _).trans ((card_filter_le _ _).trans_eq
    (by rw [Nat.card_Icc,Nat.add_sub_cancel]))

lemma start_score (k C : ℕ) (S : Finset ℕ) :
    potential (copyReps k) (2*k) (batch (2^(2*(2*k))) (active C k) (charge k S)) S ≤
      2^(6*lg k)*2^(2*(2*k)) := by
  rw [batch_sum]
  apply le_trans _ ((harmonic_rank (start_bound (C:=C) (k:=k) S)).trans ?_)
  · apply sum_le_sum
    intro n _
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  apply Nat.mul_le_mul_right
  have hh : k+2 ≤ 2^lg k := Nat.le_pow_clog (by decide) _
  rw [mul_comm 6,pow_mul]
  have h' : 4 ≤ (2^lg k)^5 := le_trans (by decide : 4 ≤ 2^5)
    (Nat.pow_le_pow_left (by omega) _)
  rw [pow_succ]
  linarith only [hh,Nat.mul_le_mul_right (2^lg k) h']

def Reduction (S T : Finset ℕ) (C k d : ℕ) : Prop :=
  ∀ X : ℕ, (k+2)^d * (∑ n ∈ front (active C k) X, debt (bankReps k) (2*k) T n) ≤
    cum (active C k) (charge k S) X

lemma reduce_score {k C d : ℕ} {S T : Finset ℕ}
    (h : (k+2)^d * potential (copyReps k) (2*k)
      (batch (2^(2*(2*k))) (active C k) (charge k S)) T ≤ 2^(2*(2*k))) :
    Reduction S T C k d := by
  intro X
  let N := 2^(2*(2*k))
  let E := active C k
  let v := charge k S
  let w := debt (bankReps k) (2*k) T
  rw [batch_sum] at h
  have ht : (∑ n ∈ front E X, w n)*N ≤
      (∑ n ∈ E, (N/cum E v n+1)*w n) * cum E v X := by
    rw [sum_mul,sum_mul]
    apply le_trans _ (sum_le_sum_of_subset (show front E X ⊆ E from filter_subset ..))
    apply sum_le_sum
    intro n hn
    have hh := (mem_filter.mp hn).2
    have hu := cum_inc E v hh
    have hp : 0 < cum E v n := (show 0 < v n from Nat.succ_pos _).trans_le
      (cum_ge (mem_filter.mp hn).1)
    have hl : N ≤ (N/cum E v n + 1)*cum E v n := by
      rw [Nat.add_mul,one_mul,mul_comm (N/cum E v n)]
      have := Nat.div_add_mod N (cum E v n)
      have := Nat.mod_lt N hp
      omega
    rw [mul_comm _ (w n),mul_assoc]
    exact Nat.mul_le_mul_left _ (hl.trans (Nat.mul_le_mul_left _ hu))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N by unfold N;positivity)
  change (k+2)^d * (∑ n ∈ front E X, w n) * N ≤ cum E v X * N
  change (k+2)^d * (∑ n ∈ E, (N/cum E v n+1)*w n) ≤ N at h
  linarith only [Nat.mul_le_mul_right (cum E v X) h,Nat.mul_le_mul_left ((k+2)^d) ht]

lemma priority_step {C d k m : ℕ} {S : Finset ℕ}
    (hh : Supply (bankReps k) (choices k) (requests C k) (24*C*k) m)
    (hb : 0 < 24*C*k) (hs : Sidon ↑S) (hl : S.card + bills C d k ≤ m) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T ⊆ S ∪ choices k ∧ Sidon ↑T ∧ T.card ≤ S.card + bills C d k ∧
      Reduction S T C k d := by
  have he : active C k ⊆ requests C k := filter_subset ..
  unfold bills at hl
  obtain ⟨T,hst,hp,ht,hc,h⟩ := weighted_halves (copyReps k) (L:=2*k)
    (batch_supply (N:=2^(2*(2*k))) (v:=charge k S) he hh) hb hs hl
  refine ⟨T,hst,hp,ht,hc,reduce_score ?_⟩
  have h₁ := h.trans (start_score k C S)
  rw [add_mul,pow_add,mul_comm d,pow_mul 2 (lg k) d,mul_comm _ (2^(6*lg k)),mul_assoc] at h₁
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.le_pow_clog (by decide : 1<2) (k+2)) d))
    (Nat.le_of_mul_le_mul_left h₁ (by positivity))

def PriorityStep (w : ℕ → ℕ) (C d K j : ℕ) (S T : Finset ℕ) :=
  S ⊆ T ∧ T ⊆ S ∪ choices (w j) ∧ (K ≤ j → Reduction S T C (w j) d)

variable {w M : ℕ → ℕ} {C d K : ℕ}

theorem priority_chain (bd : ∀ j, M j + bills C d (w j) ≤ M (j+1))
    (hc : ∀ j ≥ K, 0 < 24*C*w j ∧
      Supply (bankReps (w j)) (choices (w j)) (requests C (w j)) (24*C*w j) (M (j+1))) :
    ∃ S : ℕ → Finset ℕ, (∀ j, State M j (S j)) ∧
      ∀ j, PriorityStep w C d K j (S j) (S (j+1)) := by
  have f (k : ℕ) (S : {S // State M k S}) : ∃ T : {T // State M (k+1) T},
      PriorityStep w C d K k S.val T.val := by
    obtain ⟨S,hs,hsz,hsp⟩ := S
    by_cases hk : K ≤ k
    · have hl := (Nat.add_le_add_right hsz _).trans (bd k)
      obtain ⟨hpos,hsupply'⟩ := hc k hk
      obtain ⟨T,hst,htp,ht,hsize,hc'⟩ := priority_step hsupply' hpos hs hl
      have hprime (p) (h : p ∈ T) : p.Prime := by
        rcases mem_union.mp (htp h) with h1|h1
        · exact hsp p h1
        exact (mem_filter.mp h1).2.1
      exact ⟨⟨T,ht,hsize.trans hl,hprime⟩,hst,htp,fun _ => hc'⟩
    have ht : S.card ≤ M (k+1) := by have := bd k;omega
    exact ⟨⟨S,hs,ht,hsp⟩,Subset.rfl,subset_union_left,fun h => (hk h).elim⟩
  let start : {S // State M 0 S} := ⟨∅,by simp [State,Sidon]⟩
  let seq : (k : ℕ) → {S // State M k S} :=
    Nat.rec start (fun k s => (f k s).choose)
  exact ⟨fun k => (seq k).val,fun k => (seq k).property,fun k => (f k (seq k)).choose_spec⟩

theorem priority_sequence {r C : ℕ} (hr : 0 < r) (hC : 0 < C) :
    ∃ A : Set ℕ, Quadratic A (768*C*(8+6)*r) ∧ ∃ S : ℕ → Finset ℕ, Monotone S ∧
      (∀ j, (S j:Set ℕ) ⊆ A) ∧ ∀ᶠ j : ℕ in atTop,
        Reduction (S j) (S (j+1)) C (ladder r j) 8 := by
  let w := ladder r
  let M := fun i => credit C 8 r (w i)
  have hw : StrictMono w := ladder_mono _
  have hq : ∀ᶠ j : ℕ in atTop, M (j+1) ≤ quota (w j+1) := ladder_quota ..
  have bd : ∀ j, M j + bills C 8 (w j) ≤ M (j+1) := fun j => installment _ _ _ j hr
  have ht := hw.tendsto_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (hq.and (ht.eventually ((cost_small.and prime_pool).and (eventually_ge_atTop C))))
  have step : ∀ j ≥ K, 0 < 24*C*w j ∧
      Supply (bankReps (w j)) (choices (w j)) (requests C (w j)) (24*C*w j) (M (j+1)) := by
    intro j hj
    obtain ⟨h1,⟨h2,h3⟩,h4⟩ := hK j hj
    have hp := hC.trans_le h4
    exact ⟨by positivity,bank_supply h2 h1 h4 hp h3⟩
  obtain ⟨S,hs,h⟩ := priority_chain bd step
  have hm : Monotone S := monotone_nat_of_le_succ fun i => (h i).1
  let A := {p : ℕ | ∃ j, p ∈ S j}
  refine ⟨A,⟨?_,?_,?_⟩,S,hm,fun j _ ha => ⟨j,ha⟩,?_⟩
  · rintro p ⟨j,hj⟩
    exact (hs j).2.2 p hj
  · rintro a ⟨i,hi⟩ b ⟨j,hj⟩ c ⟨k,hk⟩ d ⟨l,hl⟩
    exact (hs (i+j+k+l)).1 a (hm (by omega : i ≤ i+j+k+l) hi)
      b (hm (by omega : j ≤ i+j+k+l) hj)
      c (hm (by omega : k ≤ i+j+k+l) hk)
      d (hm (by omega : l ≤ i+j+k+l) hl)
  · intro m
    obtain ⟨k,h1,h2⟩ := ladder_above r (2*Nat.clog 2 m)
    have hmk : m^2 ≤ 2^(w k) := by
      apply le_trans _ (Nat.pow_le_pow_right (by decide) h1)
      rw [mul_comm,pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 2
    apply le_trans _ ((hs k).2.1.trans (show M k ≤ 768*C*(8+6)*r*(Nat.clog 2 m)^2 by
      unfold M credit w
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)).trans_eq (by ring)))
    apply card_le_card
    intro p hp'
    obtain ⟨ht,j,hj⟩ := mem_filter.mp hp'
    have hl := mem_range.mp ht
    induction j with
    | zero => exact hm (Nat.zero_le _) hj
    | succ j ih =>
      by_cases hjk : j < k
      · exact hm (show j+1 ≤ k by omega) hj
      rcases mem_union.mp ((h j).2.1 hj) with hu|hu
      · exact ih hu
      have hy := (mem_filter.mp hu).2.2
      have hpow := hmk.trans (Nat.pow_le_pow_right (by omega) (hw.monotone (le_of_not_gt hjk)))
      rw [sq] at hpow
      have := Nat.le_sqrt.mpr hpow
      omega

  · filter_upwards [eventually_ge_atTop K] with k hk
    exact (h k).2.2 hk

end SidonBanks
