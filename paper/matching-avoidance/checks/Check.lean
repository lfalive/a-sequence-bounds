import MatchingAvoidance

/- The hypothesis uses only inclusion probabilities of sets of up to
   eight endpoints. No Walsh moments appear in the reader's theorem. -/
open Finset MatchingAvoidance
noncomputable section

variable {I Ω : Type} [DecidableEq I] [Fintype Ω]
variable {w : Ω → ℝ} {Y : Ω → Finset I}

def marginal (w : Ω → ℝ) (Y : Ω → Finset I) : Prop :=
  ∀ T : Finset I, T.card ≤ 8 →
    (2:ℝ)^T.card * ∑ j ∈ univ.filter (fun j => T ⊆ Y j), w j = 1

def bits (Y : Ω → Finset I) (j : Ω) (i : I) := decide (i ∈ Y j)

private lemma vanish (h : marginal w Y) (S T : Finset I) (hd : Disjoint S T)
    (hn : S.Nonempty) (hs : S.card + T.card ≤ 8) :
    ∑ j ∈ univ.filter (fun j => T ⊆ Y j), w j * chi S (bits Y j) = 0 := by
  induction S using Finset.induction_on generalizing T with
  | empty => simp at hn
  | @insert i S hi ih =>
    obtain ⟨hit,hst⟩ := disjoint_insert_left.mp hd
    rw [card_insert_of_notMem hi] at hs
    have hc : (insert i T).card = T.card + 1 := card_insert_of_notMem hit
    have eq :
        ∑ j ∈ univ.filter (fun j => T ⊆ Y j), w j * chi (insert i S) (bits Y j) =
        2 * ∑ j ∈ univ.filter (fun j => insert i T ⊆ Y j), w j * chi S (bits Y j) -
        ∑ j ∈ univ.filter (fun j => T ⊆ Y j), w j * chi S (bits Y j) := by
      simp only [sum_filter,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [chi,prod_insert hi]
      by_cases hj : T ⊆ Y j <;> by_cases hk : i ∈ Y j <;>
        simp [insert_subset_iff,hj,hk,chi,sign,bits]
      ring
    rw [eq]
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp only [chi,prod_empty,mul_one]
      have h₁ := h (insert i T) (by omega)
      have h₂ := h T (by omega)
      rw [hc,pow_succ,mul_assoc] at h₁
      exact sub_eq_zero.mpr (mul_left_cancel₀ (by positivity : (2:ℝ)^T.card ≠ 0)
        (h₁.trans h₂.symm))
    · have hdi : Disjoint S (insert i T) := disjoint_insert_right.mpr ⟨hi,hst⟩
      rw [ih (insert i T) hdi hne (by omega), ih T hst hne (by omega)]
      norm_num

private lemma moments (h : marginal w Y) : Eight w (bits Y) := by
  intro S hn hs
  simpa [avg] using vanish h S ∅ (by simp) hn (by simp [hs])

private lemma mass (h : marginal w Y) : ∑ j, w j = 1 := by
  simpa using h ∅ (by simp)

theorem matching_bound {J : Type} [DecidableEq J] (s : Finset J)
    (samples : Ω → Finset (J × Bool)) (weights : Ω → ℝ)
    (hw : ∀ j, 0 ≤ weights j)
    (h : ∀ T : Finset (J × Bool), T.card ≤ 8 →
      (2:ℝ)^T.card * ∑ j ∈ univ.filter (fun j => T ⊆ samples j), weights j = 1)
    (hs : 512 ≤ s.card) :
    (∑ j ∈ univ.filter (fun j => ∀ i ∈ s, ¬ ((i,false) ∈ samples j ∧ (i,true) ∈ samples j)),
       weights j) ≤ 4 / (s.card:ℝ)^2 := by
  simpa [Miss,bits] using four_bound (moments h) (mass h) hw s hs

#print axioms MatchingAvoidance.score_average
#print axioms MatchingAvoidance.avoidance
#print axioms MatchingAvoidance.four_bound
#print axioms matching_bound
