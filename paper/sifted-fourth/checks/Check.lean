import SiftedFourth

open Finset SiftedFourth
noncomputable section

abbrev Edge := ℤ × ℤ
abbrev Quad := Edge × Edge

def boxes (A : Finset ℤ) : Finset Quad :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2

def ratio (S D : ℤ → ℝ) (q : Quad) := D (q.1.1-q.2.1) / S (q.1.1+q.1.2)

/-- Instantiate the four pair estimates at the ordered solutions of a+b=c+d.
The estimates themselves are the analytic input in the paper. -/
theorem arithmetic_check (A : Finset ℤ) (S D : ℤ → ℝ)
    (hs : ∀ m, 0 < S m) (hd : ∀ h, 0 < D h) (K : ℝ)
    (hab : PairBound (boxes A) (fun q => q.1.1) (fun q => q.1.2) (ratio S D) K)
    (hcd : PairBound (boxes A) (fun q => q.2.1) (fun q => q.2.2) (ratio S D) K)
    (hac : PairBound (boxes A) (fun q => q.1.1) (fun q => q.2.1)
      (fun q => S (q.1.1+q.1.2) / D (q.1.1-q.2.1)) K)
    (hbd : PairBound (boxes A) (fun q => q.1.2) (fun q => q.2.2)
      (fun q => S (q.1.1+q.1.2) / D (q.2.2-q.1.2)) K)
    (f : ℤ → ℝ) :
    (∑ q ∈ boxes A, f q.1.1*f q.1.2*f q.2.1*f q.2.2) ≤
      K * (∑ x ∈ A, f x^2)^2 := by
  refine exchange (P:=A) ?_ (fun q _ => div_pos (hd _) (hs _)) hab hcd ?_ ?_ f
  · intro q hq
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hq).1
    exact ⟨(mem_product.mp h1).1,(mem_product.mp h1).2,mem_product.mp h2⟩
  · simpa only [ratio,inv_div] using hac
  intro x y
  apply le_trans _ (hbd x y)
  apply le_of_eq
  apply sum_congr rfl
  intro q hq
  have ht : q.1.1 + q.1.2 = q.2.1 + q.2.2 := (mem_filter.mp hq).2
  simp only [inv_div,show q.1.1-q.2.1=q.2.2-q.1.2 by omega]

#print axioms arithmetic_check
#print axioms SiftedFourth.four_term
#print axioms SiftedFourth.exchange_general
#print axioms SiftedFourth.perron_weights
#print axioms SiftedFourth.local_factor
#print axioms SiftedFourth.from_period

#print axioms SiftedFourth.subset_moment
#print axioms SiftedFourth.truncate
#print axioms SiftedFourth.weighted_sieve
#print axioms SiftedFourth.spectral_bound
#print axioms SiftedFourth.perron_mean
