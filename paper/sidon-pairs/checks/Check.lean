import SidonCrowds

open Finset SidonCrowds
open scoped Classical

/-! A shared set of sums to exclude, with a uniform cost for any further
pair of lists. The parameter b controls only nonzero differences.
The final bound on the number of candidate pairs uses natural numbers. -/

theorem read_exclusions {ι : Type} (F : Finset ι) (V W : ι → Finset ℤ) (U : Finset ℤ)
    (b k m L θ : ℕ)
    (hv : ∀ i ∈ F, (V i).card ≤ m) (hw : ∀ i ∈ F, bounded (W i) b)
    (hl : m * (k^2*b) ≤ L^2) (ht : F.card * (m+L) < k*θ) :
    ∃ S ⊆ U, S.card < k ∧
      (∀ A B : Finset ℤ, A.card ≤ m → bounded B b →
        ∑ z ∈ S, fibres A B z ≤ m+L) ∧
      ∀ z ∈ U \ S, load F V W z < θ := by
  have hthin : ∀ i ∈ F, thin (W i) k (k^2*b) :=
    fun i hi => thin_of_bounded (hw i hi) k
  refine ⟨hot F V W θ U, filter_subset _ _, scarce hv hthin hl ht U, ?_, ?_⟩
  · intro A B ha hb
    exact (trim hv hthin hl ht ha (thin_of_bounded hb k) U).1
  intro z hz
  obtain ⟨hu,hs⟩ := mem_sdiff.mp hz
  exact lt_of_not_ge (fun hh => hs (mem_filter.mpr ⟨hu,hh⟩))

#print axioms SidonCrowds.diagonal_cs
#print axioms SidonCrowds.charge
#print axioms SidonCrowds.scarce
#print axioms SidonCrowds.trim
#print axioms SidonCrowds.fraction
#print axioms SidonCrowds.thin_of_bounded
#print axioms SidonCrowds.energy_of_bounded
#print axioms SidonCrowds.blocked
#print axioms read_exclusions
