import ReciprocalBest

/- An external reader can state the question directly, without using Goal.
   The rational threshold 1033/500 is exactly 2.0660. -/
open ReciprocalBlocks

example : ∃ A : Set ℕ, A.Infinite ∧
    (∀ a ∈ A, 0 < a ∧ ∀ F : Finset ℕ, (∀ x ∈ F, x ∈ A ∧ x < a) →
      (∑ x ∈ F, x) ≠ a) ∧
    ∃ s : ℝ, HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s ∧ 1033/500 < s := by
  rw [show (1033:ℝ) / 500 = 2.066 by norm_num]
  exact yang_question

example : shortPrefix.card = 428 := yang_prefix.1
example : Goal 2.0661062616 := erdos_partial
