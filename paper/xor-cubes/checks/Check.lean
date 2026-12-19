import BinaryCubes

open BinaryCubes Finset

variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]

example (A : Finset V) (h : ∀ x : V, x+x = 0) :
    ∑ a : V, ∑ b : V, (∑ x ∈ A, bit A (x+a) * bit A (x+b) * bit A (x+a+b))^2 =
    ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ∑ t ∈ A, bit A (x+y+z) * bit A (x+y+t) *
      bit A (x+z+t) * bit A (y+z+t) :=
  basis A h

example (A E : Finset V) (h : ∀ x : V, x+x = 0) (W : V → ℕ)
    (hw : ∀ x ∈ A, x ∉ E → 1 ≤ W x) (he : E.card ≤ 2) :
    ∑ a : V, ∑ b : V, faces A a b ^ 2 ≤ complete A W + 8*A.card^3 := by
  apply (sieve A E h W hw).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

#print axioms BinaryCubes.shift
#print axioms BinaryCubes.basis
#print axioms BinaryCubes.short
#print axioms BinaryCubes.lost
#print axioms BinaryCubes.exceptional
#print axioms BinaryCubes.sieve
#print axioms BinaryCubes.Numeric.rounded
#print axioms BinaryCubes.Numeric.threshold
