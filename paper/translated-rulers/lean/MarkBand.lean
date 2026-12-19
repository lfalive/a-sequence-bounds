module

public import MarkGreedy
public import TranslatedRulers

/-! Recover the block counts from the low part of a pair sum. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SlidingSidon.Marker

variable {p H i j n x y z t : ℕ}
variable [Fact p.Prime]

open SlidingSidon
variable {m w A B a b u v c d : ℕ}

lemma peel (hw : 0 < w) (hl : A < B+w) (hr : B < A+w)
    (ht : a < 3) (hu : b < 3)
    (he : A+w*(a+3*u) ≡ B+w*(b+3*v) [MOD w*(3*m)]) :
    a=b ∧ u ≡ v [MOD m] := by
  have h := he.of_dvd (dvd_mul_right w (3*m))
  simp only [Nat.add_mul_mod_self_left,Nat.ModEq] at h
  have heq : A=B := small_arc (show A ≡ B [MOD w] from h) hl hr
  subst B
  have hz := Nat.ModEq.mul_left_cancel' hw.ne' (Nat.ModEq.add_left_cancel (Nat.ModEq.refl A) he)
  have hy := hz.of_dvd (dvd_mul_right 3 m)
  simp only [Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hu] at hy
  subst b
  exact ⟨rfl,Nat.ModEq.mul_left_cancel' (by decide) (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) hz)⟩

def strip (H i y q : ℕ) {m : ℕ} (z : ZMod m) :=
  q ≡ i+y+4*H*(tag H i+3*z.val) [MOD 4*H*(3*m)]

def realizes (H i q : ℕ) (z : Space p) :=
  ∃ y, y < H ∧ strip H i y q z.1 ∧ strip H i y q z.2

variable [NeZero m] {f : ℕ → ℕ} {r s l k : ℕ}

lemma extract {t : ℕ → ZMod m} {z : ℕ → ZMod m}
    (hw : 2 ≤ H) (ha : x ≤ a) (hb : x < b) (hc : x < c)
    (ha' : a < x+H) (hb' : b < x+H) (hc' : c < x+H)
    (hr : r < H) (hs : s < H) (hl : l < H) (hk : k < H)
    (rx : strip H x r (f x) (t (x/H)+z x))
    (ra : strip H a s (f a) (t (a/H)+z a))
    (rb : strip H b l (f b) (t (b/H)+z b))
    (rc : strip H c k (f c) (t (c/H)+z c))
    (hd : d=0 ∨ d=2)
    (he : f x+f a+d*(b+c) = f b+f c+d*(x+a)) :
    z x+z a=z b+z c := by
  let j (i : ℕ) := (t (i/H)+z i).val
  have h : x+r+(a+s)+d*(b+c) + 4*H*(tag H x+tag H a+3*(j x+j a)) ≡
      b+l+(c+k)+d*(x+a) + 4*H*(tag H b+tag H c+3*(j b+j c)) [MOD 4*H*(3*m)] := by
    have h₁ := ((rx.add ra).add_right (d*(b+c))).symm
    have h₂ := (rb.add rc).add_right (d*(x+a))
    rw [he] at h₁
    convert h₁.trans h₂ using 1 <;> unfold j <;> ring
  obtain ⟨ht,hj⟩ := peel (by omega)
    (by rcases hd with rfl|rfl <;> omega)
    (by rcases hd with rfl|rfl <;> omega)
    (by unfold tag;omega) (by unfold tag;omega) h
  have hz := (ZMod.natCast_eq_natCast_iff ..).mpr hj
  have hv := congrArg (Nat.cast : ℕ → ZMod m)
    (aligned hw ha hb.le hc.le ha' hb' hc' ht (fun i => (t i).val))
  simp only [j,Nat.cast_add,ZMod.natCast_zmod_val] at hz hv
  rw [add_add_add_comm,add_add_add_comm (t (b/H)),hv] at hz
  exact add_left_cancel hz

end SlidingSidon.Marker
