module

public import MarkRatio

/-! Convert occupied cyclic cells into available points of the product group. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SlidingSidon.Marker

variable {p H i j n x y z t : ℕ}
variable [Fact p.Prime]

open SlidingSidon

def stripe (H i q l : ℕ) (p : ℕ) :=
  ∃ y, y < H ∧ q ≡ i+y+4*H*(tag H i+3*l) [MOD 12*H*((p-1)*p)]

def cells (H p i : ℕ) (A : Finset ℕ) :=
  (range ((p-1)*p)).filter fun l => ∃ q ∈ A, stripe H i q l p

variable [NeZero (p-1)]

omit [NeZero (p-1)] [Fact p.Prime] in
lemma reduce {m r : ℕ} [NeZero m] (hm : m ∣ (p-1)*p)
    (h : x ≡ i+y+4*H*(tag H i+3*r) [MOD 12*H*((p-1)*p)]) :
    strip H i y x (r : ZMod m) := by
  have hw : 4*H*(3*m) ∣ 12*H*((p-1)*p) := by
    rw [show 4*H*(3*m)=12*H*m by ring]
    exact Nat.mul_dvd_mul_left _ hm
  apply (h.of_dvd hw).trans
  rw [ZMod.val_natCast]
  have ht : r ≡ r%m [MOD m] := (Nat.mod_modEq ..).symm
  exact (((ht.mul_left' 3).add_left _).mul_left' _).add_left _

lemma numbered (H p i : ℕ) [NeZero (p-1)] [Fact p.Prime] (A : Finset ℕ) :
    (cells H p i A).card ≤ (region H p i A).card := by
  apply card_le_card_of_injOn (fun l : ℕ => ((l : ZMod (p-1)),(l : ZMod p)))
  · intro l hl
    obtain ⟨q,hq,y,hy,hr⟩ := (mem_filter.mp hl).2
    exact mem_filter.mpr ⟨mem_univ _,q,hq,y,hy,
      reduce (dvd_mul_right (p-1) p) hr,reduce (dvd_mul_left p (p-1)) hr⟩
  intro l hl k hk he
  have hp := (Fact.out : p.Prime).pos
  have hd : Nat.Coprime (p-1) p :=
    (Nat.coprime_self_sub_left hp).mpr (Nat.coprime_one_left _)
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  have ht := (Nat.modEq_and_modEq_iff_modEq_mul hd).mp
    ⟨(ZMod.natCast_eq_natCast_iff ..).mp ha,(ZMod.natCast_eq_natCast_iff ..).mp hb⟩
  exact ht.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hl).1) (mem_range.mp (mem_filter.mp hk).1)

end SlidingSidon.Marker
