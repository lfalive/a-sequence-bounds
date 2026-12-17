module

public import ThinPrimes.Labels

/-! From interval estimates to a fixed partition, with matching counting bounds. -/

@[expose] public section

open Finset Real Filter
open scoped Classical
noncomputable section
namespace ThinPrimes

def inlet (U : Set ℕ) (m : ℕ) := (pool m).filter (· ∈ U)

def belt (A : ℕ → Set ℕ) (i n : ℕ) :=
  (inlet (A i) n).filter (fun p => 2*n ≤ 7*p ∧ 7*p ≤ 5*n)

lemma into_belt {A : ℕ → Set ℕ} (hpA : ∀ i, ∀ p ∈ A i, Nat.Prime p)
    {M n : ℕ} (_hm : 65536 ≤ M) (hz : n ∈ zone M) (i : ℕ) :
    lefts (tile A M i) n ⊆ lefts (belt A i n) n := by
  intro p hp
  obtain ⟨ha,hb,ht,he⟩ := left_spec hp
  have h₁ := mem_Ioc.mp (mem_filter.mp ha).1
  have h₂ := mem_Ioc.mp (mem_filter.mp hb).1
  obtain ⟨_,_,h₃,h₄⟩ := mem_filter.mp hz
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  have h₅ : p ∈ belt A i n := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_Ico.mpr (by omega),hpA i p ha'⟩,ha'⟩,by omega⟩
  have h₆ : n-p ∈ belt A i n := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_Ico.mpr (by omega),hpA i (n-p) hb'⟩,hb'⟩,by omega⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨h₅,n-p,h₆,he⟩,ht⟩

lemma weight {M N : ℕ} (hm : 1 ≤ M) (hn : M ≤ N) :
    1 ≤ log (zoomX M)^3 ∧ log (zoomX M)^3 ≤ log (zoomX N)^3 := by
  have ht : (4:ℝ) ≤ zoomX M := by unfold zoomX;exact_mod_cast (show 4 ≤ 4*M by omega)
  have h : 1 ≤ log (zoomX M) := by
    have hh := log_le_log (by norm_num : (0:ℝ) < 4) ht
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at hh
    linarith [Real.log_two_gt_d9]
  exact ⟨one_le_pow₀ h, pow_le_pow_left₀ (by linarith)
    (log_le_log (by linarith) (by unfold zoomX;gcongr)) _⟩

def Central (A : ℕ → Set ℕ) (c : ℝ) (M : ℕ) :=
  ∀ n ∈ zone M, Rich c M n → ∀ i : ℕ,
    (i:ℝ)^2 * log (zoomX n)^3 < (c/524288)*n →
    36*Nat.log 2 n ≤ (lefts (belt A i n) n).card ∧
    ∀ E : Finset ℕ, E.card < 36*Nat.log 2 n → n ∈ sums (belt A i n \ E)

lemma central_of_covers {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 65536 ≤ M)
    (h : Covers (line c) M c) : Central (line c) c M := by
  obtain ⟨K,hk,hcover⟩ := h
  intro n hn hr i hi
  have hl := (mem_filter.mp hn).2.2
  have hlt : i < K := by
    by_contra! hn'
    have hu : (n:ℝ) ≤ zoomX M := by
      unfold zoomX
      exact_mod_cast (show n ≤ 4*M by omega)
    have hkn : (K:ℝ) ≤ i := by exact_mod_cast hn'
    obtain ⟨hw,hw'⟩ := weight (by omega : 1 ≤ M) (by omega : M ≤ n)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ c/524288)).trans
      (hk.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hkn 2) hw'
        (by linarith) (by positivity))))) hi
  have ht := (hcover i hlt n hn hr).1.trans
    (card_le_card (into_belt (permanent c).1 hM hn i))
  have hs : belt (line c) i n ⊆ pool n := Subset.trans (filter_subset _ _) (filter_subset _ _)
  exact ⟨ht,withstand hs ht⟩

/-- For every positive richness threshold there is one partition of the primes.
All sufficiently large intervals use this partition, with no exceptions among
targets meeting the threshold. Sizes are uniform in the label. -/
theorem transfer {c : ℝ} (hc : 0 < c) :
    ∃ (A : ℕ → Set ℕ) (V : ℝ), 0 < V ∧
      (∀ i, ∀ p ∈ A i, Nat.Prime p) ∧
      (∀ p : ℕ, p.Prime → ∃! i, p ∈ A i) ∧
      (∀ i N : ℕ, 1 ≤ N → ((initial A i N).card:ℝ)^2 ≤ V*zoomX N*log (zoomX N)) ∧
      ∀ᶠ M : ℕ in atTop, Covers A M c ∧ Central A c M := by
  obtain ⟨V,hv,hh⟩ := all_sizes_global (show 0 < 524288/(c/16)+865 by positivity)
    ((intervals hc).mono fun _ h => h.2)
  refine ⟨line c,V,hv,(permanent c).1,(permanent c).2,hh,?_⟩
  filter_upwards [intervals hc,eventually_ge_atTop 65536] with M h hm
  exact ⟨h.1,central_of_covers hc hm h.1⟩

lemma many_targets {M : ℕ} (hM : 16 ≤ M) {D : Finset ℕ} (hd : 8*D.card ≤ M) :
    M ≤ 4*(zone M \ D).card := by
  let U := Icc ((5*M+3)/4) (7*M/4)
  have hs : U.image (fun x => 2*x) ⊆ zone M := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    have := mem_Icc.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),⟨x,by omega⟩,by omega,by omega⟩
  have hu := card_le_card hs
  rw [card_image_of_injective _ (by intro a b h; dsimp at h; omega)] at hu
  unfold U at hu
  rw [Nat.card_Icc] at hu
  have ht := le_card_sdiff D (zone M)
  omega

theorem cost {M R : ℕ} {S D : Finset ℕ} (hM : 16 ≤ M) (hd : 8*D.card ≤ M)
    (hs : S ⊆ Ioc M (2*M)) (hc : ∀ n ∈ zone M, n ∉ D → R ≤ (lefts S n).card) :
    M*R ≤ 4*S.card^2 := by
  let I := Ioc (2*M) (4*M)
  have hg : zone M \ D ⊆ I := by
    intro n hn
    obtain ⟨_,_,hl,hu⟩ := mem_filter.mp (mem_sdiff.mp hn).1
    exact mem_Ioc.mpr (by omega)
  have he : ∑ m ∈ I, (rows S m).card = S.card^2 := by
    apply rows_sq
    intro p hp q hq
    have := mem_Ioc.mp (hs hp)
    have := mem_Ioc.mp (hs hq)
    exact mem_Ioc.mpr (by omega)
  have hh : (zone M \ D).card*R ≤ S.card^2 := by
    rw [← he,← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset hg)
    apply sum_le_sum
    intro n hn
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hn
    exact (hc n ha hb).trans (card_filter_le _ _)
  exact (Nat.mul_le_mul_right R (many_targets hM hd)).trans
    (by rw [mul_assoc];exact Nat.mul_le_mul_left 4 hh : 4*(zone M \ D).card*R ≤ 4*S.card^2)

theorem log_cost {M : ℕ} {S D : Finset ℕ} (hM : 16 ≤ M) (hd : 8*D.card ≤ M)
    (hs : S ⊆ Ioc M (2*M))
    (hc : ∀ n ∈ zone M, n ∉ D → 36*Nat.log 2 n ≤ (lefts S n).card) :
    9*M*Nat.log 2 M ≤ S.card^2 := by
  have hl : M*(36*Nat.log 2 M) ≤ 4*S.card^2 := by
    refine cost hM hd hs ?_
    intro n hn hnd
    have hh := (mem_filter.mp hn).2.2.1
    exact (Nat.mul_le_mul_left 36 (Nat.log_mono_right (by omega : M ≤ n))).trans (hc n hn hnd)
  linarith only [hl]

theorem capacity {M R : ℕ} {I : Finset ℕ} {S : ℕ → Finset ℕ} (hM : 16 ≤ M)
    (hs : ∀ i ∈ I, S i ⊆ endpoints M)
    (hd : (I:Set ℕ).PairwiseDisjoint S)
    (hc : ∀ i ∈ I, ∃ D : Finset ℕ, 8*D.card ≤ M ∧
      ∀ n ∈ zone M, n ∉ D → R ≤ (lefts (S i) n).card) :
    (I.card:ℝ)^2 * R * log (zoomX M)^2 ≤ 1024*M := by
  have hu : ∑ i ∈ I, (S i).card ≤ (endpoints M).card := by
    rw [← card_biUnion hd]
    apply card_le_card
    intro p hp
    obtain ⟨i,hi,hp'⟩ := mem_biUnion.mp hp
    exact hs i hi hp'
  have hl (i : ℕ) (hi : i ∈ I) : √((M:ℝ)*R) ≤ 2*(S i).card := by
    obtain ⟨D,hD,hcover⟩ := hc i hi
    have hh := cost hM hD ((hs i hi).trans (filter_subset _ _)) hcover
    apply sqrt_le_iff.mpr
    rw [mul_pow]
    norm_num
    exact_mod_cast hh
  have hsum := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum] at hsum
  have hv : (I.card:ℝ)*√((M:ℝ)*R) ≤ 2*(endpoints M).card :=
    hsum.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by norm_num))
  have h₀ : 0 ≤ log (zoomX M) := by linarith [(log_order (by omega : 1 ≤ M) le_rfl).1]
  have h₁ := endpoints_size (by omega : 4 ≤ M)
  have h₂ : (I.card:ℝ)*√((M:ℝ)*R)*log (zoomX M) ≤ 32*M := by
    apply (mul_le_mul_of_nonneg_right hv h₀).trans
    unfold zoomX at *
    linarith only [h₁]
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),mul_pow] at h₃
  apply le_of_mul_le_mul_right _ (show 0 < (M:ℝ) by positivity)
  linarith only [h₃]

theorem low_multiplicity {M C : ℕ} {S : Finset ℕ} (hM : 16 ≤ M)
    (hs : S ⊆ Ioc M (2*M)) (hc : S.card^2 ≤ C*M) :
    M < 8*((zone M).filter (fun n => (lefts S n).card ≤ 4*C)).card := by
  by_contra! h
  have hh : M*(4*C+1) ≤ 4*S.card^2 := by
    refine cost hM h hs ?_
    intro n hn hnd
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun hu => hnd (mem_filter.mpr ⟨hn,hu⟩)))
  linarith only [hh,hc,hM]

end ThinPrimes
