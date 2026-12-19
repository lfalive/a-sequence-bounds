import SidonSubsets

/-! A reader's statement in terms of distinct positive differences.
    The inequality is stated over ℤ and has no truncated subtraction. -/

open Finset

theorem distinct_distances (A : Finset ℤ) (p : ℕ) (hp : Nat.Prime p) :
    ∃ B ⊆ A,
      (∀ x ∈ B, ∀ y ∈ B, ∀ u ∈ B, ∀ v ∈ B,
        x > y → x-y=u-v → x=u ∧ y=v) ∧
      let m := (p : ℤ)*(p-1)
      let n := (A.card : ℤ)
      ((p : ℤ)-1)*n*(4*m-n+1) ≤ 8*m^2*(B.card : ℤ) := by
  obtain ⟨B,hb,hs,ht⟩ := SidonSubsets.sidon_int A p hp
  refine ⟨B,hb,?_,?_⟩
  · intro x hx y hy u hu v hv h e
    rcases hs x hx v hv u hu y hy (by omega) with h'|h' <;> omega
  dsimp only
  by_cases ha : A.card = 0
  · simp only [ha,Nat.cast_zero,mul_zero,zero_mul]
    positivity
  have hi : (↑(4*(p*(p-1))*A.card*(p-1) : ℕ) : ℤ) ≤
      ↑(8*(p*(p-1))^2*B.card + (p-1)*A.card*(A.card-1) : ℕ) :=
    Int.ofNat_le.mpr ht
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_sub hp.one_lt.le,Nat.cast_sub (show 1 ≤ A.card by omega),
    Nat.cast_ofNat,Nat.cast_one] at hi
  nlinarith only [hi]

#print axioms SidonSubsets.partial_choice
#print axioms SidonSubsets.ruzsa
#print axioms SidonSubsets.sidon_int
#print axioms distinct_distances
