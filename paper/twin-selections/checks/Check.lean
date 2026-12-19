import TwinSelections

open TwoDecoders Finset

example (S : Finset ℕ) (L : ℕ → Finset ℕ) (F G : ℕ → ℕ → ℕ)
    (hf : ∀ i ∈ S, Set.InjOn (F i) ↑(L i)) (hg : ∀ i ∈ S, Set.InjOn (G i) ↑(L i))
    (hn : ∀ i ∈ S, 32*S.card^5*2^S.card+1 ≤ (L i).card) :
    ∃ x : ℕ → ℕ, (∀ i ∈ S, x i ∈ L i) ∧
      Reads (fun i => F i (x i)) S ∧ Reads (fun i => G i (x i)) S :=
  reversed_lists S L F G hf hg hn

example (S : Finset ℕ) (L : ℕ → Finset ℕ) (a : ℕ → ℕ)
    (hp : ∀ i ∈ S, ∀ x ∈ L i, 0 < x ∧ x < a i)
    (hn : ∀ i ∈ S, min (3^(S.card-1)) (32*S.card^5*2^S.card+1) ≤ (L i).card) :
    ∃ f g : ℕ → ℕ, (∀ i ∈ S, f i ∈ L i ∧ g i = a i - f i) ∧ Reads f S ∧ Reads g S :=
  paired L a hp hn

example : need 10 = 19683 := by decide
example : need 62 = 3^61 := by decide
example : need 63 = budget 63 := by decide

#print axioms TwoDecoders.select
#print axioms TwoDecoders.decode
#print axioms TwinHits.miss
#print axioms TwoDecoders.reversed_lists
#print axioms TwoDecoders.possibilities
#print axioms TwoDecoders.paired
