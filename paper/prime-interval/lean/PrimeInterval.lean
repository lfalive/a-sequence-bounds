import PrimeInterval.Assign
import PrimeInterval.Bounds

open Finset
open scoped Classical
noncomputable section
namespace PrimeInterval

theorem simultaneous (I : Finset ℕ) (n : ℕ → ℕ) (hsize : I.card ≤ 25000)
    (hn : ∀ i ∈ I, Even (n i) ∧ 1006632960 ≤ n i ∧ n i < 1073741824) : Assign I n := by
  apply allocate
  intro i hi
  obtain ⟨he,hl,hr⟩ := hn i hi
  exact (show 4*I.card ≤ 100000 by omega).trans (central he hl hr)

theorem simultaneous_wide (I : Finset ℕ) (n : ℕ → ℕ) (hsize : I.card ≤ 5500)
    (hn : ∀ i ∈ I, Even (n i) ∧ 989855744 ≤ n i ∧ n i < 1098907648) : Assign I n := by
  apply allocate
  intro i hi
  obtain ⟨he,hl,hr⟩ := hn i hi
  exact (show 4*I.card ≤ 22000 by omega).trans (full he hl hr)

end PrimeInterval
