import ReciprocalBest

/- An external reader can state the question directly, without using Goal.
   The rational threshold 1033/500 is exactly 2.0660. -/
open ReciprocalBlocks

set_option maxRecDepth 10000

example : ∃ A : Set ℕ, A.Infinite ∧
    (∀ a ∈ A, 0 < a ∧ ∀ F : Finset ℕ, (∀ x ∈ F, x ∈ A ∧ x < a) →
      (∑ x ∈ F, x) ≠ a) ∧
    ∃ s : ℝ, HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s ∧ 1033/500 < s := by
  rw [show (1033:ℝ) / 500 = 2.066 by norm_num]
  exact compact_answer

example : ∃ F : Finset ℕ, F.card = 326 ∧
    (∀ x ∈ F, 0 < x ∧ ∀ U : Finset ℕ, U ⊆ F → (∀ y ∈ U, y < x) → (∑ z ∈ U, z) ≠ x) ∧
    (1033:ℝ)/500 < ∑ x ∈ F, 1 / (x:ℝ) := by
  have h := witness326
  refine ⟨compactSet,h.1,?_,?_⟩
  · intro x hx
    have hmem := List.mem_toFinset.mp (show x ∈ seq326.toFinset from hx)
    have hb : 0 < x ∧ x < 281036 := by simpa using List.all_eq_true.mp checkedBounds x hmem
    exact ⟨hb.1,h.2.1 x hx⟩
  rw [show (1033:ℝ) / 500 = 2.066 by norm_num]
  exact h.2.2

example : before326.card = 325 ∧ (∑ x ∈ before326, 1 / (x:ℝ)) < 2.066 := before_crossing
example : (∑ x ∈ compactSet, x) + 1 = 42887522 := compactTotal
example : shortPrefix.card = 428 := yang_prefix.1
example : Goal 2.0661062616 := erdos_partial
