import PairedRulers

/- Reader's check of the extension theorem with row totals N + 2j.
   The two old sets are Sidon. The conclusion gives a new mark for
   each column, and both enlarged sets are still Sidon. -/
open Finset PairedRulers

def IsSidon (U : Finset ℕ) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ e ∈ U, a+b=c+e → a=c ∨ a=e

private theorem insert_safe {U : Finset ℕ} {x : ℕ} (h : IsSidon U) (hx : ¬Conflict U x) :
    x ∉ U ∧ IsSidon (insert x U) := by
  have hs (a) (ha : a ∈ U) (b) (hb : b ∈ U) (c) (hc : c ∈ U) : x+c ≠ a+b :=
    fun eq => hx (Or.inr (Or.inr ⟨a,ha,b,hb,c,hc,eq⟩))
  have hm (a) (ha : a ∈ U) (b) (hb : b ∈ U) : x+x ≠ a+b :=
    fun eq => hx (Or.inr (Or.inl ⟨a,ha,b,hb,by omega⟩))
  refine ⟨fun hu => hx (Or.inl hu),?_⟩
  intro a ha b hb c hc e he eq
  simp only [mem_insert] at ha hb hc he
  rcases ha with rfl|ha <;> rcases hb with rfl|hb <;>
    rcases hc with rfl|hc <;> rcases he with rfl|he <;> try omega
  · exact (hm _ hc _ he eq).elim
  · exact (hs _ hc _ he _ hb eq).elim
  · have := hs _ hc _ he _ ha;omega
  · exact (hm _ ha _ hb eq.symm).elim
  · have := hs _ ha _ hb _ he;omega
  · have := hs _ ha _ hb _ hc;omega
  exact h _ ha _ hb _ hc _ he eq

theorem paired_extension (N d : ℕ) (u v : ℕ → ℕ) (A : Finset ℕ)
    (hs : ∀ j ∈ Icc 1 d, u j + v j = N + 2*j)
    (hu : IsSidon ((Icc 1 d).image u)) (hv : IsSidon ((Icc 1 d).image v))
    (hb : ∀ x ∈ A, 0 < x ∧ x < N) (hc : d^3+d < A.card + d^2/4) :
    ∃ x ∈ A, x ∉ (Icc 1 d).image u ∧ IsSidon (insert x ((Icc 1 d).image u)) ∧
      N-x ∉ (Icc 1 d).image v ∧ IsSidon (insert (N-x) ((Icc 1 d).image v)) := by
  have ht : EqualSums N d u v := by
    intro a ha b hb c hc he
    rw [hs _ ha,hs _ hb,hs _ hc]
    omega
  obtain ⟨x,hx,h₁,h₂⟩ := PairedRulers.extend ht A (fun p hp => (hb p hp).2) hc
  exact ⟨x,hx,(insert_safe hu h₁).1,(insert_safe hu h₁).2,insert_safe hv h₂⟩

#print axioms PairedRulers.price
#print axioms PairedRulers.cover
#print axioms PairedRulers.extend
#print axioms paired_extension
