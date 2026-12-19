import WindowRulers

open Finset WindowRulers

/-! The two prescribed-sum columns. All arithmetic is over the integers.
    Repetitions are allowed in the two equal sums. -/
def column (t : ℕ) (g : ℕ → ℤ) (i : ℕ) : ℤ :=
  if t = 0 then g i else 2*(i:ℤ)-g i

def offset (t i : ℕ) : ℤ := if t = 0 then 0 else -2*(i:ℤ)

theorem read_repair (k m : ℕ) (A E : Finset ℕ) (f : ℕ → ℤ) (L : ℕ → Finset ℤ)
    (hd : Disjoint E A)
    (hv : ∀ t ∈ ({0,1} : Finset ℕ), ∀ n, Sidon (column t f) (A ∩ win k n))
    (hs : ∀ i ∈ E, ∀ x ∈ L i, ∀ t ∈ ({0,1} : Finset ℕ), ∀ n, i ∈ win k n →
      ∀ a ∈ A ∩ win k n, ∀ b ∈ A ∩ win k n, ∀ c ∈ A ∩ win k n,
      column t (fun _ => x) i + column t f a ≠ column t f b + column t f c)
    (hm : ∀ i ∈ E, (E ∩ Ico (i+1-k) (i+k)).card ≤ m)
    (hl : ∀ i ∈ E, 2*((2*k)^2 + 2*m*(2*k)^2) < (L i).card) :
    ∃ g, (∀ a ∈ A, g a = f a) ∧ (∀ i ∈ E, g i ∈ L i) ∧
      ∀ t ∈ ({0,1} : Finset ℕ), ∀ n, Sidon (column t g) ((E ∪ A) ∩ win k n) := by
  have equiv (t : ℕ) (g : ℕ → ℤ) (S : Finset ℕ) :
      Sidon (shift offset t g) S ↔ Sidon (column t g) S := by
    have he (a b c d : ℕ) :
        shift offset t g a + shift offset t g b = shift offset t g c + shift offset t g d ↔
        column t g a + column t g b = column t g c + column t g d := by
      by_cases h : t = 0 <;> simp only [shift,offset,column,h,ite_true,ite_false] <;> omega
    simp only [Sidon,he]
  have h₀ : Valid offset {0,1} k f A := fun t ht n => (equiv _ _ _).mpr (hv t ht n)
  have h₁ : ∀ i ∈ E, ∀ x ∈ L i, Separated offset {0,1} k f A i x := by
    intro i hi x hx t ht n hw a ha b hb c hc he
    apply hs i hi x hx t ht n hw a ha b hb c hc
    by_cases h : t = 0 <;> simp only [shift,offset,column,h,ite_true,ite_false] at he ⊢ <;> omega
  obtain ⟨g,hg,hg',h⟩ := repair offset L hd h₀ h₁ hm
    (fun i hi => by simpa [cost] using hl i hi)
  exact ⟨g,hg,hg',fun t ht n => (equiv _ _ _).mp (h t ht n)⟩

#print axioms WindowRulers.pair_code
#print axioms WindowRulers.decode
#print axioms WindowRulers.repair
#print axioms WindowRulers.Sidon.distances
#print axioms read_repair
