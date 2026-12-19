import SidonAxes
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel

/-! # The two independent translations used in the extension argument

Here v is the sum of the translations of the two curves. For
two rows with four distinct parameters, a difference within one
type, or a sum across types, determines v. -/

namespace SidonOffsets

variable {K : Type*} [Field K] {a b c d a' b' c' d' : K} {v v' : K × K}

def point (a : K) : K × K := (a,a^2)

def target (a b : K) (v : K × K) := point a - point b + v

lemma identify (two : (2 : K) ≠ 0) (h : a ≠ c)
    (he : point a - point c = point a' - point c') :
    a = a' ∧ c = c' :=
  SidonAxes.ordered two h (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem left_difference (two : (2 : K) ≠ 0) (hac : a ≠ c) (hbd : b ≠ d)
    (hi : target a b v = target a' b' v') (hj : target c d v = target c' d' v')
    (hz : point a - point c = point a' - point c') : v = v' := by
  have he : point b - point d = point b' - point d' := by
    calc
      _ = (point a - point c) - (target a b v - target c d v) := by unfold target;abel
      _ = _ := by rw [hz,hi,hj];unfold target;abel
  obtain ⟨rfl,_⟩ := identify two hac hz
  obtain ⟨rfl,_⟩ := identify two hbd he
  exact add_left_cancel hi

theorem right_difference (two : (2 : K) ≠ 0) (hac : a ≠ c) (hbd : b ≠ d)
    (hi : target a b v = target a' b' v') (hj : target c d v = target c' d' v')
    (hz : point d - point b = point d' - point b') : v = v' := by
  apply left_difference two hac hbd hi hj
  calc
    _ = (target a b v - target c d v) - (point d - point b) := by unfold target;abel
    _ = _ := by rw [hi,hj,hz];unfold target;abel

theorem cross_sum (two : (2 : K) ≠ 0) (hac : a ≠ c) (hbd : b ≠ d)
    (hi : target a b v = target a' b' v') (hj : target c d v = target c' d' v')
    (hz : target a d v = target a' d' v') : v = v' := by
  apply left_difference two hac hbd hi hj
  calc
    _ = target a d v - target c d v := by unfold target;abel
    _ = _ := by rw [hz,hj];unfold target;abel

/-- Once the sum v is fixed, a nonzero scalar coefficient
determines the remaining translation. -/
theorem affine (u : K) (hu : u ≠ 0) (w s s' : K × K)
    (h : w + u • s = w + u • s') : s = s' := by
  have he := add_left_cancel h
  have hx : u * s.1 = u * s'.1 := congrArg Prod.fst he
  have hy : u * s.2 = u * s'.2 := congrArg Prod.snd he
  exact Prod.ext (mul_left_cancel₀ hu hx) (mul_left_cancel₀ hu hy)

end SidonOffsets
