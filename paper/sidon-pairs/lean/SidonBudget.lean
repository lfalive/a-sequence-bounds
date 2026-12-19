import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing exceptional rows and completing the choice

The first part uses scaled charges in [0,1/2]. The second part is
a numerical form of the local lemma for the remaining product space. -/

open Finset
open scoped Classical
noncomputable section
namespace SidonBudget

variable {ι Ω : Type*} {I : Finset ι} {D : Finset Ω} {a : ℝ}

def potential (I : Finset ι) (w : ι → ℝ) := ∑ i ∈ I, Real.exp (w i)

lemma exp_small {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1/2) :
    Real.exp x ≤ 1 + 2*x := by
  apply (Real.exp_bound_div_one_sub_of_interval h (by linarith)).trans
  rw [div_le_iff₀ (show 0 < 1 - x by linarith)]
  nlinarith

lemma average {v : Ω → ℝ} (hd : D.Nonempty)
    (h : ∑ y ∈ D, v y ≤ D.card * a) : ∃ y ∈ D, v y ≤ a := by
  by_contra! he
  have hh : ∑ _y ∈ D, a < ∑ y ∈ D, v y := sum_lt_sum_of_nonempty hd he
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.not_ge h

theorem choose_step (w : ι → ℝ) (X : Ω → ι → ℝ)
    (hd : D.Nonempty) (hx : ∀ y ∈ D, ∀ i ∈ I, 0 ≤ X y i ∧ X y i ≤ 1/2)
    (ha : ∀ i ∈ I, ∑ y ∈ D, X y i ≤ D.card * a) :
    ∃ y ∈ D, potential I (fun i => w i + X y i) ≤
      Real.exp (2*a) * potential I w := by
  apply average hd
  unfold potential
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  calc
    ∑ y ∈ D, Real.exp (w i + X y i)
        ≤ ∑ y ∈ D, (1 + 2 * X y i) * Real.exp (w i) := by
      refine sum_le_sum fun y hy => ?_
      rw [add_comm,Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (exp_small (hx y hy i hi).1 (hx y hy i hi).2) (Real.exp_pos _).le
    _ ≤ D.card * (Real.exp (2*a) * Real.exp (w i)) := by
      rw [←sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        _ ≤ D.card * (2*a + 1) := by linarith only [ha i hi]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

def attainable (next : ℕ → Ω → Finset Ω) (x : Ω) : ℕ → Ω → Prop
  | 0,y => y = x
  | n+1,y => ∃ z, attainable next x n z ∧ y ∈ next n z

/-- The state can record the whole prefix. A transition is an allowed choice,
and w is the cumulative scaled charge on each remaining row. -/
theorem choose_path (next : ℕ → Ω → Finset Ω) (x : Ω) (w : Ω → ι → ℝ)
    (hz : ∀ i ∈ I, w x i = 0) (n : ℕ)
    (h : ∀ l < n, ∀ z, attainable next x l z → (next l z).Nonempty ∧
      (∀ y ∈ next l z, ∀ i ∈ I, 0 ≤ w y i - w z i ∧ w y i - w z i ≤ 1/2) ∧
      (∀ i ∈ I, ∑ y ∈ next l z, (w y i - w z i) ≤ (next l z).card * a)) :
    ∃ z, attainable next x n z ∧
      potential I (w z) ≤ Real.exp (n * (2*a)) * I.card := by
  induction n with
  | zero =>
    refine ⟨x,rfl,?_⟩
    unfold potential
    have hs : (∑ i ∈ I, Real.exp (w x i)) = ∑ _i ∈ I, (1 : ℝ) :=
      sum_congr rfl (fun i hi => by rw [hz i hi,Real.exp_zero])
    simp [hs]
  | succ n ih =>
    obtain ⟨z,hz',hp⟩ := ih (fun l hl => h l (Nat.lt_succ_of_lt hl))
    obtain ⟨h₁,h₂,h₃⟩ := h n (by omega) z hz'
    obtain ⟨y,hy,he⟩ := choose_step (w z) (fun y i => w y i - w z i) h₁ h₂ h₃
    refine ⟨y,⟨z,hz',hy⟩,?_⟩
    simp only [add_sub_cancel] at he
    apply he.trans
    rw [Nat.cast_succ,add_mul,one_mul,add_comm,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le

theorem each_charge {w : ι → ℝ} {T : ℝ} (h : potential I w < Real.exp T) :
    ∀ i ∈ I, w i < T := by
  intro i hi
  exact Real.exp_lt_exp.mp ((single_le_sum (f:=fun j => Real.exp (w j))
    (fun _ _ => (Real.exp_pos _).le) hi).trans_lt h)

section Local

variable {p : ι → ℝ} {g : Finset ι → ℝ} {N : ι → Finset ι}

/-- g(S) is the probability of avoiding all events in S. In a product
space the last inequality follows by deleting all neighbours of i. -/
structure Avoidance (I : Finset ι) (p : ι → ℝ) (g : Finset ι → ℝ)
    (N : ι → Finset ι) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ p i
  cost : ∀ i ∈ I, p i ≤ 1/4
  budget : ∀ i ∈ I, ∑ j ∈ N i, p j ≤ 1/4
  domain : ∀ i ∈ I, N i ⊆ I
  mass : ∀ S ⊆ I, 0 ≤ g S
  start : g ∅ = 1
  step : ∀ S ⊆ I, ∀ i ∈ S, g (S.erase i) - p i * g ((S.erase i) \ N i) ≤ g S

theorem remove_events (h : Avoidance I p g N) (S : Finset ι) (hS : S ⊆ I) :
    ∀ T ⊆ S, (1 - 2 * ∑ i ∈ S \ T, p i) * g T ≤ g S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro T ht
    by_cases he : T = S
    · simp [he]
    obtain ⟨i,hi,hit⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨ht,he⟩)
    have hiI := hS hi
    have hs := (erase_subset i S).trans hS
    have hrec := ih _ (erase_ssubset hi) hs
    have hx := hrec ((S.erase i) \ N i) sdiff_subset
    have hz : S.erase i \ (S.erase i \ N i) ⊆ N i := by
      intro j hj
      exact by_contradiction fun hn => (mem_sdiff.mp hj).2
        (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,hn⟩)
    have hc := (sum_le_sum_of_subset_of_nonneg hz
      (fun j hj _ => h.nonneg j (h.domain i hiI hj))).trans (h.budget i hiI)
    have hleft : 1/2 * g (S.erase i \ N i) ≤ g (S.erase i) :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith only [hc])
        (h.mass _ (sdiff_subset.trans hs))) hx
    have hratio : (1-2*p i) * g (S.erase i) ≤ g S := by
      linarith only [h.step S hS i hi,mul_le_mul_of_nonneg_left hleft (h.nonneg i hiI)]
    have ht' : T ⊆ S.erase i := subset_erase.mpr ⟨ht,hit⟩
    have hsum : ∑ j ∈ S \ T, p j = p i + ∑ j ∈ S.erase i \ T, p j := by
      rw [← add_sum_erase _ _ (mem_sdiff.mpr ⟨hi,hit⟩)]
      congr 2
      ext j
      simp only [mem_sdiff,mem_erase]
      tauto
    rw [hsum]
    apply le_trans _ hratio
    apply le_trans _ (mul_le_mul_of_nonneg_left (hrec T ht') (by linarith [h.cost i hiI]))
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (h.mass T (ht.trans hS))
    have ht0 : 0 ≤ ∑ j ∈ S.erase i \ T, p j :=
      sum_nonneg (fun j hj => h.nonneg j (hs (mem_sdiff.mp hj).1))
    linarith only [mul_nonneg (h.nonneg i hiI) ht0]

theorem local_lemma (h : Avoidance I p g N) : 0 < g I := by
  suffices ∀ S ⊆ I, 0 < g S from this I (Subset.refl _)
  intro S hS
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi⟩ := hs
      have hh := remove_events h S hS (S.erase i) (erase_subset _ _)
      have he : S \ S.erase i = {i} := by ext j;simp;grind
      rw [he,sum_singleton] at hh
      exact lt_of_lt_of_le (mul_pos (by linarith [h.cost i (hS hi)])
        (ih _ (erase_ssubset hi) ((erase_subset _ _).trans hS))) hh
    rw [not_nonempty_iff_eq_empty.mp hs,h.start]
    exact zero_lt_one

end Local
end SidonBudget
