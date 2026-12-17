import ThinPrimes

/- Reader's check. The main example spells out the intervals, ordered
   representation count, strict pairs and the quantifier order. -/
open Finset Real Filter
open scoped Classical
noncomputable section

private def primes (M : ℕ) := (Ioc M (2*M)).filter Nat.Prime
private def ways (S : Finset ℕ) (n : ℕ) := S.filter fun p => ∃ q ∈ S, p+q=n

example {c : ℝ} (hc : 0 < c) :
    ∃ (A : ℕ → Set ℕ) (V : ℝ), 0 < V ∧
      (∀ i, ∀ p ∈ A i, Nat.Prime p) ∧
      (∀ p : ℕ, p.Prime → ∃! i, p ∈ A i) ∧
      (∀ i N : ℕ, 1 ≤ N →
        (((Icc 1 N).filter (· ∈ A i)).card:ℝ)^2 ≤ V*(4*N)*log (4*N)) ∧
      ∀ᶠ M : ℕ in atTop, ∃ J : ℕ, c/524288 * (4*M) ≤ (J:ℝ)^2 * log (4*M)^3 ∧
        ∀ i < J, ∀ n : ℕ, Even n → 5*M ≤ 2*n → 2*n ≤ 7*M →
        c * (4*M) ≤ ((ways (primes M) n).card:ℝ) * log (4*M)^2 →
          let S := (Ioc M (2*M)).filter (· ∈ A i)
          36 * Nat.log 2 n ≤ ((ways S n).filter (fun p => p < n-p)).card ∧
          ∀ E : Finset ℕ, E.card < 36*Nat.log 2 n →
            ∃ p ∈ S \ E, ∃ q ∈ S \ E, p+q=n := by
  obtain ⟨A,V,hV,hp,hu,hsize,h⟩ := ThinPrimes.transfer hc
  refine ⟨A,V,hV,hp,hu,hsize,?_⟩
  filter_upwards [h] with M hm
  obtain ⟨J,hJ,hc'⟩ := hm.1
  refine ⟨J,hJ,?_⟩
  intro i hi n he hl hr ha
  obtain ⟨h₁,h₂⟩ := hc' i hi n (mem_filter.mpr ⟨mem_range.mpr (by omega),he,hl,hr⟩) ha
  refine ⟨h₁,?_⟩
  intro E hE
  obtain ⟨⟨p,q⟩,hpq,hpq'⟩ := mem_image.mp (h₂ E hE)
  exact ⟨p,(mem_product.mp hpq).1,q,(mem_product.mp hpq).2,hpq'⟩

#print axioms ThinPrimes.transfer
#print axioms ThinPrimes.capacity
#print axioms ThinPrimes.log_cost
#print axioms ThinPrimes.low_multiplicity
