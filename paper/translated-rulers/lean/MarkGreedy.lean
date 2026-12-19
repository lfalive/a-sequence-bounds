module

public import MarkBudget
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max

/-! Distinct marks on overlapping windows from lists of size at least H. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SlidingSidon.Marker

variable {p H i j n x y z t : ℕ}
variable [Fact p.Prime]

variable {X : Type} [Nonempty X] {S : Finset ℕ} {L : ℕ → Finset X}

structure Separate (H : ℕ) (L : ℕ → Finset X) (S : Finset ℕ) (c : ℕ → X) : Prop where
  pick : ∀ i ∈ S, c i ∈ L i
  distinct : ∀ x ∈ S, ∀ y ∈ S, x < y → y < x+H → c x ≠ c y

lemma colour (hw : 0 < H) (hl : ∀ i ∈ S, H ≤ (L i).card) :
    ∃ c, Separate H L S c := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    · let i := S.max' he
      have hi : i ∈ S := S.max'_mem he
      obtain ⟨f,hf⟩ := ih (S.erase i) (erase_ssubset hi)
        (fun j hj => hl _ (mem_of_mem_erase hj))
      let U := Ico (i+1-H) i
      have hu : (U.image f).card < (L i).card := by
        apply lt_of_le_of_lt card_image_le
        unfold U
        rw [Nat.card_Ico]
        have := hl i hi
        omega
      obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card hu
      let c (j : ℕ) := if j=i then a else f j
      refine ⟨c,?_,?_⟩
      · intro j hj
        by_cases h : j=i
        · subst j
          simpa [c] using ha
        simpa [c,h] using hf.pick j (mem_erase.mpr ⟨h,hj⟩)
      intro x hx y hy hxy hyx
      have hyi : y ≤ i := S.le_max' _ hy
      have hxi : x ≠ i := by omega
      by_cases h : y=i
      · subst y
        change c x ≠ c i
        simp only [c,ite_eq_right hxi,ite_eq_left rfl]
        intro hm
        apply hn
        exact mem_image.mpr ⟨x,mem_Ico.mpr ⟨by omega,hxy⟩,hm⟩
      simpa [c,h,hxi] using hf.distinct x (mem_erase.mpr ⟨hxi,hx⟩)
        y (mem_erase.mpr ⟨h,hy⟩) hxy hyx
    refine ⟨fun _ => Classical.choice (inferInstance : Nonempty X),?_,?_⟩
    · intro x hx;exact (he ⟨x,hx⟩).elim
    intro x hx;exact (he ⟨x,hx⟩).elim

end SlidingSidon.Marker
