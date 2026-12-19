module

public import MarkCount
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Tauto

/-! Subtract pairs in common coordinate fibres from the second moment. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SlidingSidon.Marker

variable {p H i j n x y z t : ℕ}
variable [Fact p.Prime]

section
variable {X Y : Type} [DecidableEq Y]
def hits (B : Finset X) (f : X → Y) := (B ×ˢ B).filter (fun z => f z.1=f z.2)
lemma entries [Fintype Y] (B : Finset X) (f : X → Y) :
    B.card^2 ≤ Fintype.card Y * (hits B f).card := by
  let Q := fun y => B.filter (fun x => f x=y)
  have hx : B.card = ∑ y, (Q y).card :=
    card_eq_sum_card_fiberwise (f:=f) (fun _ _ => mem_univ _)
  have he : (hits B f).card = ∑ y, (Q y).card^2 := by
    apply (card_eq_sum_card_fiberwise (s:=hits B f) (t:=univ)
      (f:=fun z => f z.1) (fun _ _ => mem_univ _)).trans
    apply sum_congr rfl
    intro y _
    rw [sq,← card_product]
    apply congrArg Finset.card
    ext z
    simp only [hits, Q, mem_filter, mem_product]
    grind
  rw [hx,he]
  simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]
    using sum_mul_sq_le_sq_mul_sq (univ : Finset Y) (fun _ => (1:ℕ)) (fun y => (Q y).card)
end

variable [NeZero (p-1)] {e : Colour p → ℕ} {g : Colour p}

omit [Fact p.Prime] [NeZero (p-1)] in
lemma diff_count (B : Finset (Space p)) :
    (diff B).card+(hits B Prod.fst).card+(hits B Prod.snd).card = B.card^2+B.card := by
  have hi : (hits B Prod.fst ∩ hits B Prod.snd).card = B.card := by
    refine card_bij' (fun z _ => z.1) (fun z _ => (z,z)) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun _ h => (mem_product.mp (mem_filter.mp (mem_inter.mp h).1).1).1
    · intro x hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,rfl⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,rfl⟩⟩
    exact fun _ h => Prod.ext rfl (Prod.ext (mem_filter.mp (mem_inter.mp h).1).2
      (mem_filter.mp (mem_inter.mp h).2).2)
  have hu : (diff B).card + (hits B Prod.fst ∪ hits B Prod.snd).card = B.card^2 := by
    have he : hits B Prod.fst ∪ hits B Prod.snd =
        (B ×ˢ B).filter fun z => ¬ (z.1.1 ≠ z.2.1 ∧ z.1.2 ≠ z.2.2) := by
      ext z
      simp only [hits, mem_union,mem_filter]
      tauto
    rw [he,sq,← card_product]
    exact card_filter_add_card_filter_not _
  have hr := card_union_add_card_inter (hits B Prod.fst) (hits B Prod.snd)
  omega

theorem estimate (he : ∀ x, g^(e x)=x) (B : Finset (Space p)) :
    ∑ t, (menu e B t).card^2 + (hits B Prod.fst).card + (hits B Prod.snd).card ≤
      B.card^2+p*B.card := by
  simp_rw [away_count]
  rw [sum_add_distrib,total]
  have hp := (Fact.out : p.Prime).pos
  have : B.card ≤ p*B.card := Nat.le_mul_of_pos_left _ hp
  have ht := cross he B
  have hd := diff_count B
  rw [Nat.sub_mul,one_mul]
  omega

end SlidingSidon.Marker
