import JointWindows

open JointWindows

/-! Prescribed row sums of either parity. The input h gives the three
    consequences of the affine projection on a fixed window. -/
namespace Prescribed

variable {ι : Type*}

def endpoint (w x : ι → ℤ) (i : ι) (s : Bool) : ℤ :=
  if s then x i else w i - x i

def doubled (w x : ι → ℤ) (i : ι) (s : Bool) : ℤ :=
  w i + sign s * (2 * x i - w i)

lemma twice (w x : ι → ℤ) (i : ι) (s : Bool) :
    doubled w x i s = 2 * endpoint w x i s := by
  cases s <;> norm_num [doubled, endpoint, sign]
  omega

theorem read_prescribed {p : ℕ} [Fact p.Prime] {l : ℤ}
    (hl : 0 < l) (ho : Odd l) (hp : 2*l < (p : ℤ)) {w x : ι → ℤ}
    (hw : Function.Injective w) (hd : ∀ a b, w a - w b < l)
    (h : ∀ a b c d s t u v,
      doubled w x a s + doubled w x b t = doubled w x c u + doubled w x d v →
      w a+w b=w c+w d ∧ sign s+sign t=sign u+sign v ∧
      sign s*tag p l (w a)+sign t*tag p l (w b) =
      sign u*tag p l (w c)+sign v*tag p l (w d)) : Joint (endpoint w x) := by
  have hh : Joint (doubled w x) := window hl ho hp hw hd h
  intro a b c d s t u v he
  apply hh
  simp only [twice]
  omega

end Prescribed

#print axioms JointWindows.same
#print axioms JointWindows.mixed
#print axioms JointWindows.signed
#print axioms JointWindows.parity
#print axioms JointWindows.unroll
#print axioms JointWindows.decode
#print axioms JointWindows.window
#print axioms Prescribed.read_prescribed
