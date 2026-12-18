import PrimeInterval

open Finset

theorem count_in_box (n : ℕ) (he : Even n) (hn : n ∈ Ico 1006632960 1073741824) :
    100000 ≤ ((Icc 486539265 553648127).filter fun p =>
      p.Prime ∧ (n-p).Prime ∧ n-p ∈ Icc 486539265 553648127).card :=
  PrimeInterval.central he (mem_Ico.mp hn).1 (mem_Ico.mp hn).2

theorem all_targets (n : ℕ → ℕ)
    (h : ∀ i < 25000, Even (n i) ∧ 1006632960 ≤ n i ∧ n i < 1073741824) :
    ∃ p q : ℕ → ℕ, (∀ i < 25000, (p i).Prime ∧ (q i).Prime ∧ p i + q i = n i ∧
      p i ∈ Icc 486539265 553648127 ∧ q i ∈ Icc 486539265 553648127) ∧
      ((range 25000).image p ∪ (range 25000).image q).card = 50000 := by
  obtain ⟨p,q,hp,hq⟩ := PrimeInterval.simultaneous (range 25000) n (by rw [card_range])
    (fun i hi => h i (mem_range.mp hi))
  rw [card_range] at hq
  exact ⟨p,q,fun i hi => hp i (mem_range.mpr hi),hq⟩

#print axioms count_in_box
#print axioms all_targets
#print axioms PrimeInterval.full
#print axioms PrimeInterval.simultaneous_wide
