import PrimeHankel

open Finset PrimeHankel
open scoped Classical
noncomputable section

/-- The only inputs are a lower mass estimate and a bound for the third
moment of the number of admissible first coordinates of each rectangle. -/
theorem trace_check (P E : Finset ℕ) (w : ℕ → ℝ) (X : ℝ) (hx : 0 < X)
    (hw : 0 < ∑ i ∈ E, w i^2)
    (hm : 146*X*(∑ i ∈ E, w i^2) ≤ mass P (entry E w))
    (hd : ∑ v ∈ tiles E, ((starts P v).card:ℝ)^3 ≤ (21022*X)^3) :
    X * gram P (entry E w) < mass P (entry E w)^2 :=
  threshold _ _ _ _ hx hw hm (hankel_trace P E w (L:=21022*X) (by positivity) hw hd)

#print axioms PrimeHankel.cutoff_compare
#print axioms PrimeHankel.trace_split
#print axioms PrimeHankel.diagonal_lower
#print axioms PrimeHankel.trace_upper
#print axioms PrimeHankel.singleton_trace
#print axioms PrimeHankel.four_labels
#print axioms PrimeHankel.threshold
#print axioms PrimeHankel.grouped
#print axioms PrimeHankel.multiplicity_eq
#print axioms PrimeHankel.rectangles_bound
#print axioms PrimeHankel.hankel_trace
#print axioms trace_check
