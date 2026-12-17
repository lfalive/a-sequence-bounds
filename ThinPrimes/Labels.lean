module

public import ThinPrimes.Intervals

/-! Permanent labels and the transfer theorem for all intervals simultaneously. -/

@[expose] public section

open Finset Real Filter
open scoped Classical
noncomputable section
namespace ThinPrimes

def rev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, i => 2*rev d i + (i.testBit d).toNat

lemma rev_parent (d i : ℕ) : rev (d+1) i / 2 = rev d i := by
  rw [rev]
  cases i.testBit d <;> simp
  omega

lemma rev_bound (d i : ℕ) : rev d i < 2^d := by
  induction d with
  | zero => simp [rev]
  | succ d ih =>
    rw [rev,pow_succ]
    cases i.testBit d <;> simp <;> omega

lemma observed {d i j : ℕ} (h : rev d i = rev d j) :
    ∀ k < d, i.testBit k = j.testBit k := by
  induction d with
  | zero => intro k hk;omega
  | succ d ih =>
    intro k hk
    by_cases ht : k=d
    · subst k
      rw [rev,rev] at h
      cases hx : i.testBit d <;> cases hy : j.testBit d <;> simp [hx,hy] at h ⊢ <;> omega
    exact ih (by rw [← rev_parent d i,← rev_parent d j,h]) k (by omega)

lemma rev_inj {d i j : ℕ} (hi : i < 2^d) (hj : j < 2^d) (h : rev d i = rev d j) :
    i = j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases ht : k < d
  · exact observed h k ht
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp ht)
  rw [Nat.testBit_lt_two_pow (hi.trans_le he),Nat.testBit_lt_two_pow (hj.trans_le he)]

lemma rev_onto {d j : ℕ} (hj : j < 2^d) : ∃ i < 2^d, rev d i = j := by
  have hh : (range (2^d)).image (rev d) = range (2^d) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (rev_bound _ _)
    rw [card_image_of_injOn (by
      intro x hx y hy h
      exact rev_inj (mem_range.mp hx) (mem_range.mp hy) h)]
  have h : j ∈ (range (2^d)).image (rev d) := by rw [hh];exact mem_range.mpr hj
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  exact ⟨i,mem_range.mp hi,he⟩

lemma nested (i : ℕ) {e d : ℕ} (h : e ≤ d) :
    palette d (rev d i) ⊆ palette e (rev e i) := by
  induction d,h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ d hd ih =>
    have ht := hierarchy.2.2 d (rev (d+1) i)
    rw [rev_parent] at ht
    exact ht.trans ih

def enough (c : ℝ) (m d : ℕ) :=
  c * zoomX m ≤ 8192 * (4:ℝ)^d * log (zoomX m)^3

def level (c : ℝ) (m : ℕ) := if h : ∃ d, enough c m d then Nat.find h else 0

lemma reaches {c : ℝ} {m d : ℕ} (h : enough c m d) :
    enough c m (level c m) ∧ level c m ≤ d := by
  have hh : ∃ d, enough c m d := ⟨_,h⟩
  rw [level,dite_eq_left hh]
  exact ⟨Nat.find_spec hh,Nat.find_min' hh h⟩

def line (c : ℝ) (i : ℕ) : Set ℕ := {p |
  i < 2^level (c/2) p ∧ p ∈ palette (level (c/2) p) (rev (level (c/2) p) i)}

theorem permanent (c : ℝ) :
    (∀ i, ∀ p ∈ line c i, p.Prime) ∧
    (∀ p : ℕ, p.Prime → ∃! i, p ∈ line c i) := by
  refine ⟨fun _ _ h => h.2.1,?_⟩
  intro p hp
  let d := level (c/2) p
  have hm := hierarchy.2.1 d p hp
  obtain ⟨j,⟨hj,hp'⟩,huniq⟩ := hm
  obtain ⟨i,hi,he⟩ := rev_onto hj
  refine ⟨i,⟨hi,?_⟩,?_⟩
  · change p ∈ palette d (rev d i)
    rwa [he]
  intro l hl
  exact rev_inj hl.1 hi ((huniq _ ⟨rev_bound d l,hl.2⟩).trans he.symm)

def tile (A : ℕ → Set ℕ) (M i : ℕ) := (Ioc M (2*M)).filter (fun p => p ∈ A i)

lemma depth_interval {c : ℝ} {M p d : ℕ} (hM : 65536 ≤ M) (hc : 0 < c)
    (hp : p ∈ Ioc M (2*M)) (hd : enough c M d) :
    level (c/16) M ≤ level (c/2) p ∧ level (c/2) p ≤ d := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hp
  have hu : 0 < zoomX M := by unfold zoomX;positivity
  have hv : 2 ≤ zoomX M := by
    rw [zoomX]
    exact_mod_cast (show 2 ≤ 4*M by omega)
  have h₁ : zoomX M ≤ zoomX p := by
    unfold zoomX
    gcongr
  have h₂ : zoomX p ≤ 2*zoomX M := by
    unfold zoomX
    exact_mod_cast (show 4*p ≤ 2*(4*M) by omega)
  have ht : 0 ≤ log (zoomX M) := log_nonneg (by linarith)
  have hh := log_le_log hu h₁
  have hh' : log (zoomX p) ≤ 2*log (zoomX M) := by
    refine le_trans (b:=log (2*zoomX M)) ?_ ?_
    · exact log_le_log (hu.trans_le h₁) h₂
    rw [log_mul (by norm_num) hu.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<2) hv]
  have h : enough (c/2) p d := by
    have := pow_le_pow_left₀ ht hh 3
    unfold enough at hd ⊢
    linarith only [hd,mul_le_mul_of_nonneg_left this
      (by positivity : 0 ≤ (8192:ℝ)*4^d),mul_le_mul_of_nonneg_left h₂ hc.le]
  obtain ⟨he,hle⟩ := reaches h
  refine ⟨(reaches (d:=level (c/2) p) ?_).2,hle⟩
  unfold enough at he ⊢
  have h₃ := pow_le_pow_left₀ (ht.trans hh) hh' 3
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,he,
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (8192:ℝ)*4^level (c/2) p)]

lemma sandwich {c : ℝ} {M d i : ℕ} (hM : 65536 ≤ M) (hc : 0 < c)
    (hd : enough c M d) (hi : i < 2^level (c/16) M) :
    localClass M d (rev d i) ⊆ tile (line c) M i ∧
    tile (line c) M i ⊆ localClass M (level (c/16) M) (rev (level (c/16) M) i) := by
  rw [← palette_section,← palette_section]
  constructor
  · intro p hp
    obtain ⟨hm,hh⟩ := section_mem.mp hp
    have hd' := depth_interval hM hc hm hd
    exact mem_filter.mpr ⟨hm,hi.trans_le (Nat.pow_le_pow_right (by decide) hd'.1),
      nested i hd'.2 hh⟩
  intro p hp
  obtain ⟨hm,hh⟩ := mem_filter.mp hp
  have hd' := depth_interval hM hc hm hd
  exact section_mem.mpr ⟨hm,nested i hd'.1 hh.2⟩

lemma have_level {c : ℝ} {M d : ℕ} (hc : 0 < c) (hd : enough c M d) :
    enough (c/16) M (level (c/16) M) := by
  apply (reaches (d:=d) ?_).1
  unfold enough at hd ⊢
  have : 0 ≤ c * zoomX M := by unfold zoomX;positivity
  linarith

lemma lefts_mono {A B : Finset ℕ} {n : ℕ} (h : A ⊆ B) :
    lefts A n ⊆ lefts B n := by
  intro p hp
  obtain ⟨ha,hb,ht,he⟩ := left_spec hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨h ha,n-p,h hb,he⟩,ht⟩

def count (B : Finset ℕ) (m : ℕ) :=
  ((lefts (pool m) m).filter fun p => edge m p ⊆ B).card

def good (B : Finset ℕ) (m : ℕ) := (lefts (pool m) m).filter fun p => edge m p ⊆ B

lemma losing {B D : Finset ℕ} {m : ℕ} :
    count B m ≤ count (B \ D) m + D.card := by
  let U := good B m \ good (B \ D) m
  have hl (p : ℕ) (hp : p ∈ U) : ∃ x ∈ edge m p, x ∈ D := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    by_contra! h
    exact hb (mem_filter.mpr ⟨h₁,fun x hx => mem_sdiff.mpr ⟨h₂ hx,h x hx⟩⟩)
  choose! f hf he using hl
  have hu : U.card ≤ D.card := by
    apply card_le_card_of_injOn f he
    intro p hp q hq heq
    have h₁ := left_spec (mem_filter.mp (mem_sdiff.mp hp).1).1
    have h₂ := left_spec (mem_filter.mp (mem_sdiff.mp hq).1).1
    have ha := hf p hp
    have hb := hf q hq
    simp only [edge,mem_insert,mem_singleton] at ha hb
    omega
  have hs : good (B \ D) m ⊆ good B m := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans sdiff_subset⟩
  unfold U at hu
  rw [card_sdiff_of_subset hs] at hu
  change (good B m).card ≤ (good (B \ D) m).card + _
  omega

def sums (A : Finset ℕ) := (A.product A).image (fun pq => pq.1 + pq.2)

lemma recover_count {A : Finset ℕ} {m : ℕ} (h : A ⊆ pool m) :
    count A m = (lefts A m).card := by
  apply congrArg Finset.card
  ext p
  constructor
  · intro hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    rw [edge,insert_subset_iff,singleton_subset_iff] at hb
    obtain ⟨_,_,ht,he⟩ := left_spec ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb.1,m-p,hb.2,he⟩,ht⟩
  intro hp
  obtain ⟨ha,hb,ht,he⟩ := left_spec hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h ha,m-p,h hb,he⟩,ht⟩,
    by rw [edge,insert_subset_iff,singleton_subset_iff];exact ⟨ha,hb⟩⟩

theorem withstand {A : Finset ℕ} {n : ℕ} (h : A ⊆ pool n)
    (hr : 36*Nat.log 2 n ≤ (lefts A n).card)
    (E : Finset ℕ) (he : E.card < 36*Nat.log 2 n) : n ∈ sums (A \ E) := by
  have ht := losing (B:=A) (D:=E) (m:=n)
  rw [recover_count h,recover_count (sdiff_subset.trans h)] at ht
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (lefts (A \ E) n).card)
  obtain ⟨ha,hb,_,hx⟩ := left_spec hp
  exact mem_image.mpr ⟨(p,n-p),mem_product.mpr ⟨ha,hb⟩,hx⟩

/-- A property of a single target, with both primes in the same interval. -/
def Rich (c : ℝ) (M n : ℕ) :=
  c * zoomX M ≤ ((pairs M n).card:ℝ) * log (zoomX M)^2

def Covers (A : ℕ → Set ℕ) (M : ℕ) (c : ℝ) : Prop :=
  ∃ J : ℕ, c/524288 * zoomX M ≤ (J:ℝ)^2 * (log (zoomX M))^3 ∧
    ∀ i < J, ∀ n ∈ zone M, Rich c M n →
      36*Nat.log 2 n ≤ (lefts (tile A M i) n).card ∧
      ∀ E : Finset ℕ, E.card < 36*Nat.log 2 n → n ∈ sums (tile A M i \ E)

theorem intervals {c : ℝ} (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop, Covers (line c) M c ∧
      ∀ i, ((tile (line c) M i).card:ℝ)^2 ≤
        (524288/(c/16)+865)*zoomX M*log (zoomX M) := by
  filter_upwards [zoom_top.eventually (level_exists hc),
    zoom_top.eventually ((tendsto_log_atTop).eventually_ge_atTop 1),
    eventually_ge_atTop 65536] with M h₁ h₂ hM
  change 1 ≤ log (zoomX M) at h₂
  obtain ⟨d,hd,hd'⟩ := h₁
  let e := level (c/16) M
  have hd₁ : enough c M d := hd'
  have he' : enough (c/16) M e := have_level hc hd₁
  have upper (i : ℕ) : ((tile (line c) M i).card:ℝ)^2 ≤
      (524288/(c/16)+865)*zoomX M*log (zoomX M) := by
    have big : tile (line c) M i ⊆ localClass M e (rev e i) := by
      rw [← palette_section]
      intro p hp
      obtain ⟨hm',hh⟩ := mem_filter.mp hp
      exact section_mem.mpr ⟨hm',nested i (depth_interval hM hc hm' hd₁).1 hh.2⟩
    have hh : ((tile (line c) M i).card:ℝ) ≤ (localClass M e (rev e i)).card :=
      Nat.cast_le.mpr (card_le_card big)
    exact (pow_le_pow_left₀ (by positivity) hh 2).trans
      (all_sizes (show 0<c/16 by positivity) hM h₂ he' (rev e i))
  refine ⟨?_,upper⟩

  have hj := many_groups h₂ he' (by omega : 2^e ≤ 2*2^e)
  refine ⟨2^e,by linarith only [hj],?_⟩
  intro i hi n hn hrich
  obtain ⟨small,big⟩ := sandwich hM hc hd₁ hi
  have hs : tile (line c) M i ⊆ endpoints M := big.trans (filter_subset _ _)
  have ht := (indexed_cover hM hn h₂ hd hrich (rev d i)).trans (card_le_card (lefts_mono small))
  exact ⟨ht,withstand (hs.trans (eligible hM hn).2.1) ht⟩

def initial (A : ℕ → Set ℕ) (i N : ℕ) := (Icc 1 N).filter (· ∈ A i)

lemma cutting (A : ℕ → Set ℕ) (i N : ℕ) :
    (initial A i N).card ≤ (initial A i ((N+1)/2)).card + (tile A ((N+1)/2) i).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p hp
  obtain ⟨h,hp'⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Icc.mp h
  by_cases hx : p ≤ (N+1)/2
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,hx⟩,hp'⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr (by omega),hp'⟩)

lemma log_order {M N : ℕ} (hm : 1 ≤ M) (hn : M ≤ N) :
    1 ≤ log (zoomX M) ∧ log (zoomX M) ≤ log (zoomX N) := by
  have ht : (4:ℝ) ≤ zoomX M := by unfold zoomX;exact_mod_cast (show 4 ≤ 4*M by omega)
  have hh := log_le_log (by norm_num : (0:ℝ) < 4) ht
  rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at hh
  exact ⟨by linarith [Real.log_two_gt_d9],log_le_log (by linarith) (by unfold zoomX;gcongr)⟩

theorem all_sizes_global {A : ℕ → Set ℕ} {C : ℝ} (hc : 0 < C)
    (ha : ∀ᶠ M : ℕ in atTop, ∀ i, ((tile A M i).card:ℝ)^2 ≤ C*zoomX M*log (zoomX M)) :
    ∃ V : ℝ, 0 < V ∧ ∀ i N : ℕ, 1 ≤ N →
      ((initial A i N).card:ℝ)^2 ≤ V*zoomX N*log (zoomX N) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ha.and (eventually_ge_atTop 5))
  let V : ℝ := 20*C+2*T+1
  have hv : 0 < V := by unfold V;positivity
  refine ⟨V,hv,?_⟩
  intro i N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hn
    let M := (N+1)/2
    have hn' := (log_order hn le_rfl).1
    by_cases h : T ≤ M
    case neg =>
      have ht : (N:ℝ) ≤ 2*T := by exact_mod_cast (show N ≤ 2*T by unfold M at h;omega)
      have hs : ((initial A i N).card:ℝ) ≤ N := by
        have hh := card_filter_le (Icc 1 N) (· ∈ A i)
        rw [Nat.card_Icc] at hh
        exact_mod_cast (show (initial A i N).card ≤ N from hh.trans (by omega))
      apply (pow_le_pow_left₀ (by positivity) hs 2).trans
      apply le_trans _ (le_mul_of_one_le_right (by unfold zoomX;positivity) hn')
      rw [sq,zoomX]
      exact mul_le_mul (by unfold V;linarith) (by linarith) (by positivity) hv.le
    obtain ⟨ha',hm⟩ := hT M h
    have hl : M < N := by unfold M at *;omega
    have hx : 5 * zoomX M ≤ 3 * zoomX N := by
      unfold zoomX
      exact_mod_cast (show 5*(4*M) ≤ 3*(4*N) by unfold M at *;omega)
    have hy := ih M hl (by omega)
    have hj : ((initial A i N).card:ℝ) ≤ (initial A i M).card + ((tile A M i).card:ℝ) :=
      by exact_mod_cast cutting A i N
    have h₁ (x y : ℝ) : (x+y)^2 ≤ 3/2*x^2+3*y^2 := by nlinarith only [sq_nonneg (x-2*y)]
    apply (pow_le_pow_left₀ (by positivity) hj 2).trans
    apply (h₁ _ _).trans
    have hz : 20*C ≤ V := by unfold V;linarith
    have hu : 3/2*V*zoomX M+3*C*zoomX M ≤ V*zoomX N := by
      linarith only [mul_le_mul_of_nonneg_left hx hv.le,
        mul_le_mul_of_nonneg_right hz (by unfold zoomX;positivity : 0 ≤ zoomX M),
        show 0 ≤ V * zoomX M by unfold zoomX;positivity]
    obtain ⟨h₃,h₄⟩ := log_order (by omega : 1 ≤ M) hl.le
    linarith only [hy,ha' i,mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ log (zoomX M)),
      mul_le_mul_of_nonneg_left h₄ (by unfold zoomX;positivity : 0 ≤ V*zoomX N)]

end ThinPrimes
