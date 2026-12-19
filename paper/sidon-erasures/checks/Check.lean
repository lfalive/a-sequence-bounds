import SidonErasures
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Independent reading of the weighted estimate. We assume only that
equal pair sums in the union come from the same unordered pair.
Each block receives a single weight. The translated supports can overlap. -/
open Finset
open SidonErasures

theorem weighted_blocks {ι : Type} (I : Finset ι) (A : ι → Finset ℕ)
    (B U : Finset ℕ) (c : ι → ℝ) (w : ℕ → ℝ)
    (hs : ∀ a ∈ I.biUnion A, ∀ b ∈ I.biUnion A, ∀ x ∈ I.biUnion A,
      ∀ y ∈ I.biUnion A, a+b=x+y → (a=x ∧ b=y) ∨ (a=y ∧ b=x))
    (hd : ∀ i ∈ I, ∀ j ∈ I, ∀ a ∈ A i, a ∈ A j → i=j)
    (hc : ∀ i ∈ I, 0 ≤ c i)
    (hu : ∀ i ∈ I, ∀ a ∈ A i, ∀ b ∈ B, a+b ∈ U ∧ c i ≤ w (a+b)) :
    ((B.card:ℝ) * ∑ i ∈ I, (A i).card * c i)^2 ≤
      (∑ z ∈ U, (w z)^2) *
        ((B.card:ℝ) * (↑(B.card-1):ℝ) + (I.biUnion A).card*(B.card:ℝ)) := by
  classical
  let P := I.biUnion A
  have hD : Distinct (↑P : Set ℕ) := by
    intro a ha b hb x hx y hy h₁ h₂ he
    rcases hs b hb x hx y hy a ha (by omega) with h|h <;> omega
  let f (a : ℕ) := ∑ i ∈ I, if a ∈ A i then c i else 0
  have hf : ∀ i ∈ I, ∀ a ∈ A i, f a = c i := by
    intro i hi a ha
    unfold f
    rw [sum_eq_single_of_mem i hi,ite_eq_left ha]
    exact fun j hj hn => ite_eq_right (fun h => hn (hd j hj i hi a h ha))
  have he : (∑ a ∈ P, f a) = ∑ i ∈ I, (A i).card * c i := by
    unfold P
    rw [sum_biUnion]
    · apply sum_congr rfl
      intro i hi
      rw [sum_congr (s₂:=A i) (g:=fun _ => c i) rfl (hf i hi),sum_const,nsmul_eq_mul]
    exact fun i hi j hj h => disjoint_left.mpr fun a ha hb => h (hd i hi j hj a ha hb)
  rw [← he]
  apply weighted (P:=P) hD (fun _ h => h) _ f w
  · intro a ha
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    rw [hf i hi a h]
    exact hc i hi
  · intro a ha b hb
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    rw [hf i hi a h]
    exact (hu i hi a h b hb).2
  · intro a ha b hb
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    exact (hu i hi a h b hb).1

#print axioms common_budget
#print axioms simultaneous
#print axioms one_block
#print axioms weighted
#print axioms weighted_blocks
