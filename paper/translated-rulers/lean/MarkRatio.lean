module

public import MarkRules

/-! Explicit choices in the uniform sufficient condition. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SlidingSidon.Marker

variable {p H i j n x y z t : ℕ}
variable [Fact p.Prime]

variable {k : ℕ}

omit [Fact p.Prime] in
theorem uniform (hw : 2 ≤ H) (hl : 2*H < p) (hu : p ≤ 4*H) :
    plenty H p (2*H) := by
  refine ⟨by omega,by omega,?_⟩
  have hv : 2*H+1-H=H+1 := by omega
  have hv' : 2*H+2-H=H+2 := by omega
  rw [bill,hv,hv']
  have hx : 2*(p-1-2*H) ≤ p-2 := by omega
  calc
    _ = H^2*(p*(2*(p-1-2*H))) := by ring
    _ ≤ H^2*(p*(p-2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx)
    _ ≤ H^2*(p-1)^2 := by
      apply Nat.mul_le_mul_left
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p by omega)
      rw [show 2+u-1=u+1 by omega, Nat.add_sub_cancel_left]
      nlinarith
    _ < _ := by
      rw [mul_comm]
      apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (show 0 < p-1 by omega))
      nlinarith

theorem universal (hw : 2 ≤ H) :
    ∃ (p k : ℕ), p.Prime ∧ plenty H p k ∧ 2*H < p ∧ p ≤ 4*H ∧ p*k ≤ 8*H^2 := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2*H) (by omega)
  refine ⟨p,2*H,hp,uniform hw hl (by omega),hl,by omega,?_⟩
  apply (Nat.mul_le_mul_right (2*H) hu).trans
  exact le_of_eq (by ring)

theorem check32 : plenty 32 41 39 ∧ 41*39=1599 := by
  unfold plenty bill
  decide

end SlidingSidon.Marker
