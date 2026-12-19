module

public import MarkCells

/-!
Selecting from finite lists of natural numbers.
This is the specialization with centres i, cell width H and low scale 4H.
We express the second column with addition to avoid truncated subtraction.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SlidingSidon.Marker

variable {H p k : ℕ} [Fact p.Prime]
variable {A : ℕ → Finset ℕ} {S : Finset ℕ}

omit [Fact p.Prime] in
lemma block_bound (hw : 2 ≤ H) (S : Finset ℕ) (j : ℕ) :
    (S.filter fun i => i/H=j).card ≤ H := by
  have sub : (S.filter fun i => i/H=j) ⊆ Ico (j*H) (j*H+H) := by
    intro i hi
    have he := (mem_filter.mp hi).2
    have hl := (Nat.le_div_iff_mul_le (show 0 < H by omega)).mp he.ge
    have hu := (Nat.div_lt_iff_lt_mul (show 0 < H by omega)).mp
      (show i/H < j+1 by omega)
    rw [Nat.add_mul, one_mul] at hu
    exact mem_Ico.mpr ⟨hl, hu⟩
  have h := card_le_card sub
  rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at h

/-- A single selection for the two columns on every window meeting the finite set S.
After orienting a collision, its least index x can be put on the left.
Equal single entries are ruled out by taking each index twice. -/
theorem pair_selection (hw : 2 ≤ H) (hp : plenty H p k)
    (hc : ∀ i ∈ S, p*k ≤ (cells H p i (A i)).card) :
    ∃ f : ℕ → ℕ, (∀ i ∈ S, f i ∈ A i) ∧
      ∀ x ∈ S, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, x ≤ a → x < b → x < c →
        a < x+H → b < x+H → c < x+H →
        f x + f a ≠ f b + f c ∧
        f x + f a + 2*(b+c) ≠ f b + f c + 2*(x+a) := by
  let _ : NeZero (p-1) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
  obtain ⟨f,hf,hr⟩ := assign (S:=S) (A:=A) hw hp
    (fun i hi => (hc i hi).trans (numbered H p i (A i))) (block_bound hw S)
  refine ⟨f,hf,?_⟩
  intro x hx a ha b hb c hc' xa xb xc ax bx cx
  have hu := hr x hx a ha b hb c hc' xa xb xc ax bx cx
  exact ⟨by simpa only [zero_mul, add_zero] using hu 0 (Or.inl rfl), hu 2 (Or.inr rfl)⟩

end SlidingSidon.Marker
