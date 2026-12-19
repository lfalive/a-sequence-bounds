module

public import MarkCode
public import Mathlib.Data.Finset.Sigma

/-! Count marks in a translate and ordered pairs of distinct marks. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SlidingSidon.Marker

variable {p H i j n x y z t : ℕ}
variable [Fact p.Prime]

variable [NeZero (p-1)] {e : Colour p → ℕ} {g : Colour p}

def menu (e : Colour p → ℕ) (B : Finset (Space p)) (t : Space p) :=
  univ.filter fun x => t+mark e x ∈ B

omit [NeZero (p-1)] in
lemma menu_iff {B : Finset (Space p)} {t : Space p} {c : Colour p} :
    c ∈ menu e B t ↔ t+mark e c ∈ B := by simp [menu]

theorem total (e : Colour p → ℕ) (B : Finset (Space p)) :
    ∑ t, (menu e B t).card = (p-1)*B.card := by
  have hh : ((univ : Finset (Colour p)) ×ˢ B).card = (p-1)*B.card := by
    rw [card_product,card_univ,csize]
  rw [← card_sigma, ← hh]
  refine card_bij' (fun z _ => (z.2,z.1+mark e z.2))
    (fun z _ => ⟨z.2-mark e z.1,z.1⟩) ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_product.mpr ⟨mem_univ _,menu_iff.mp (mem_sigma.mp hz).2⟩
  · intro z hz
    refine mem_sigma.mpr ⟨mem_univ _,menu_iff.mpr ?_⟩
    simpa only [sub_add_cancel] using (mem_product.mp hz).2
  · rintro ⟨u,v⟩ _
    simp only [add_sub_cancel_right]
  rintro ⟨u,v⟩ _
  simp only [sub_add_cancel]

def diff (B : Finset (Space p)) :=
  (B ×ˢ B).filter fun z => z.1.1 ≠ z.2.1 ∧ z.1.2 ≠ z.2.2

def away (e : Colour p → ℕ) (B : Finset (Space p)) (t : Space p) :=
  ((menu e B t) ×ˢ (menu e B t)).filter fun z => z.1 ≠ z.2

omit [NeZero (p-1)] in
lemma away_count (e : Colour p → ℕ) (B : Finset (Space p)) (t : Space p) :
    (menu e B t).card^2 = (away e B t).card + (menu e B t).card := by
  rw [sq,←card_product]
  symm
  unfold away
  have hi : ((menu e B t ×ˢ menu e B t).filter fun z => ¬ z.1 ≠ z.2).card =
      (menu e B t).card := by
    refine card_bij' (fun z _ => z.1) (fun z _ => (z,z)) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
    · exact fun _ h => mem_filter.mpr ⟨mem_product.mpr ⟨h,h⟩,by simp⟩
    exact fun _ h => Prod.ext rfl (not_not.mp (mem_filter.mp h).2)
  exact hi ▸ card_filter_add_card_filter_not (s:=menu e B t ×ˢ menu e B t) (fun z => z.1 ≠ z.2)

theorem cross (he : ∀ x, g^(e x)=x) (B : Finset (Space p)) :
    ∑ t, (away e B t).card ≤ (diff B).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun z => (z.1+mark e z.2.1,z.1+mark e z.2.2))
  · rintro ⟨t,a,b⟩ h
    obtain ⟨hab,hn⟩ := mem_filter.mp (mem_sigma.mp h).2
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    refine mem_filter.mpr ⟨mem_product.mpr ⟨menu_iff.mp ha,menu_iff.mp hb⟩,?_⟩
    constructor
    · change t.1+(mark e a).1 ≠ t.1+(mark e b).1
      intro hx
      have hm : a*a = b*a := plus he (congrArg (fun y => y+(mark e a).1) (add_left_cancel hx))
      exact hn (mul_right_cancel hm)
    change t.2+(a : ZMod p) ≠ t.2+(b : ZMod p)
    exact fun hi => hn (Units.ext (add_left_cancel hi))
  rintro ⟨t,a,b⟩ h ⟨s,c,d⟩ _ ht
  have hn : a ≠ b := (mem_filter.mp (mem_sigma.mp h).2).2
  obtain ⟨hu,hv⟩ := Prod.mk.inj ht
  have hx : mark e a + mark e d = mark e b + mark e c := by
    apply add_left_cancel (a:=t)
    rw [←add_assoc,←add_assoc t,hu,hv,add_assoc,add_assoc,add_comm (mark e c)]
  rcases sidon he hx with h|h
  · exact (hn h).elim
  subst c
  have ht : t=s := add_right_cancel hu
  subst s
  have hb : b=d := mark_inj e (add_left_cancel hv)
  rw [hb]

end SlidingSidon.Marker
