module

public import MarkCheb

/-! A common translation serving every list in one block. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SlidingSidon.Marker

variable {p H i j n x y z t : ℕ}
variable [Fact p.Prime]

variable [NeZero (p-1)] {e : Colour p → ℕ} {g : Colour p}
variable {k : ℕ} {B : Finset (Space p)}

def plenty (H p k : ℕ) := H ≤ k ∧ k ≤ p-1 ∧
  H*p*k*(p-1-k) < (p-1)^2*bill H k

lemma strict (he : ∀ x, g^(e x)=x) (hp : plenty H p k) (hs : p*k ≤ B.card) :
    H*(shut H e B).card < (p-1)*p := by
  obtain ⟨C,hc,hm⟩ := exists_subset_card_eq hs
  have ht : shut H e B ⊆ shut H e C := by
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (card_le_card ?_) (mem_filter.mp ht).2⟩
    intro u hu
    exact menu_iff.mpr (hc (menu_iff.mp hu))
  apply lt_of_le_of_lt (Nat.mul_le_mul_left H (card_le_card ht))
  obtain ⟨hk,hu,hh⟩ := hp
  have hd := moment he hk hm hu
  have hpp := (Fact.out : p.Prime).pos
  by_contra! hn
  have hx := Nat.mul_le_mul_left ((p-1)*bill H k) hn
  have hy := Nat.mul_le_mul_left H hd
  have hz := Nat.mul_lt_mul_of_pos_left hh hpp
  nlinarith only [hx,hy,hz]

theorem translate {S : Finset ℕ} {Z : ℕ → Finset (Space p)}
    (he : ∀ x, g^(e x)=x) (hp : plenty H p k)
    (hs : S.card ≤ H) (hz : ∀ i ∈ S, p*k ≤ (Z i).card) :
    ∃ t, ∀ i ∈ S, H ≤ (menu e (Z i) t).card := by
  by_contra! hn
  have ht : (univ : Finset (Space p)) ⊆ S.biUnion fun i => shut H e (Z i) := by
    intro t _
    obtain ⟨i,hi,hb⟩ := hn t
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have hc := (card_le_card ht).trans card_biUnion_le
  rw [card_univ,ssize] at hc
  have hx : 0 < p-1 := Nat.pos_of_ne_zero (NeZero.ne _)
  have hy : 0 < (p-1)*p := Nat.mul_pos hx (Fact.out : p.Prime).pos
  have hu : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hc
    omega
  have hb : ∑ i ∈ S, H*(shut H e (Z i)).card < ∑ _ ∈ S, (p-1)*p :=
    sum_lt_sum_of_nonempty hu (fun i hi => strict he hp (hz i hi))
  rw [←mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at hb
  exact hb.not_ge (Nat.mul_le_mul hs hc)

end SlidingSidon.Marker
