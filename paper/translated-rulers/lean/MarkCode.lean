module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! Ruzsa marks in the product of two cyclic groups. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SlidingSidon.Marker

variable {p H i j n x y z t : ℕ}
variable [Fact p.Prime]

abbrev Space (p : ℕ) := ZMod (p-1) × ZMod p
abbrev Colour (p : ℕ) := (ZMod p)ˣ

lemma csize (p : ℕ) [Fact p.Prime] : Fintype.card (Colour p) = p-1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]

lemma ssize (p : ℕ) [Fact p.Prime] [NeZero (p-1)] :
    Fintype.card (Space p) = (p-1)*p := by rw [Fintype.card_prod,ZMod.card,ZMod.card]

def mark (e : Colour p → ℕ) (x : Colour p) : Space p := (e x,(x : ZMod p))

lemma exists_map (p : ℕ) [Fact p.Prime] :
    ∃ g : Colour p, ∃ e : Colour p → ℕ, ∀ x, g^(e x)=x := by
  obtain ⟨g,h⟩ := IsCyclic.exists_monoid_generator (α:=Colour p)
  have hf : ∀ x, ∃ n : ℕ, g^n=x := fun x => h x
  exact ⟨g,fun x => Classical.choose (hf x),fun x => Classical.choose_spec (hf x)⟩

variable {e : Colour p → ℕ} {g : Colour p} {a b c d : Colour p}

theorem plus (he : ∀ x, g^(e x)=x) (h : (mark e a).1+(mark e b).1 =
    (mark e c).1+(mark e d).1) : a*b=c*d := by
  change (e a : ZMod (p-1)) + e b = e c + e d at h
  rw [←Nat.cast_add,←Nat.cast_add] at h
  have ho : orderOf g ∣ p-1 := by
    rw [← csize p]
    exact orderOf_dvd_card
  have ht : (e a+e b)%orderOf g=(e c+e d)%orderOf g :=
    ((ZMod.natCast_eq_natCast_iff ..).mp h).of_dvd ho
  have hu := congrArg (fun n => g^n) ht
  simpa only [pow_mod_orderOf,pow_add,he] using hu

theorem sidon (he : ∀ x, g^(e x)=x)
    (h : mark e a + mark e b = mark e c + mark e d) : a=c ∨ a=d := by
  have hv : (a : ZMod p) * b = (c : ZMod p) * d :=
    congrArg (fun w : Colour p => (w : ZMod p)) (plus he (congrArg Prod.fst h))
  have hx : (a : ZMod p)+b = (c : ZMod p)+d := congrArg Prod.snd h
  have hz : ((a : ZMod p)-c)*((a : ZMod p)-d)=0 := by
    rw [show (d : ZMod p) = a+b-c by rw [hx];ring] at hv ⊢
    linear_combination -hv
  exact (mul_eq_zero.mp hz).imp (fun h => Units.ext (sub_eq_zero.mp h))
    (fun h => Units.ext (sub_eq_zero.mp h))

omit [Fact p.Prime] in
lemma mark_inj (e : Colour p → ℕ) : Function.Injective (mark e) :=
  fun _ _ h => Units.ext (congrArg Prod.snd h)

end SlidingSidon.Marker
