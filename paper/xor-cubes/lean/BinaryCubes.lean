module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! Three-dimensional affine cubes with all degeneracies included.
The ambient group can be any finite abelian group of exponent two. -/
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace BinaryCubes

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable (A E : Finset G)

def bit (x : G) : ℕ := if x ∈ A then 1 else 0

def faces (a c : G) : ℕ :=
  ∑ x ∈ A, bit A (x+a) * bit A (x+c) * bit A (x+a+c)

def complete (W : G → ℕ) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ∑ t ∈ A,
    W (x+y+z) * W (x+y+t) * W (x+z+t) * W (y+z+t)

section Faces
variable [Fintype G]

lemma shift (two : ∀ x : G, x+x = 0) (x : G) (f : G → ℕ) :
    ∑ a : G, bit A (x+a) * f a = ∑ y ∈ A, f (x+y) := by
  have half (a : G) : x+(x+a) = a := by rw [← add_assoc,two,zero_add]
  have eq : ∑ a : G, bit A (x+a) * f a = ∑ y : G, bit A y * f (x+y) := by
    refine sum_bij' (fun a _ => x+a) (fun y _ => x+y) (by simp) (by simp)
      (fun a _ => half a) (fun y _ => half y) ?_
    intro a _
    rw [half]
  rw [eq]
  simp [bit]

theorem basis (two : ∀ x : G, x+x = 0) :
    ∑ a : G, ∑ c : G, faces A a c ^ 2 = complete A (bit A) := by
  simp only [faces,pow_two,sum_mul_sum]
  conv_lhs =>
    enter [2,a]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  let F (a c : G) := bit A (x+a+c) * ∑ t ∈ A,
    bit A (t+a) * bit A (t+c) * bit A (t+a+c)
  have eq (a : G) : (∑ c : G, ∑ t ∈ A,
      bit A (x+a)*bit A (x+c)*bit A (x+a+c)*(bit A (t+a)*bit A (t+c)*bit A (t+a+c))) =
      bit A (x+a) * ∑ z ∈ A, F a (x+z) := by
    rw [← shift A two x (F a)]
    simp only [F,mul_sum]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro t _
    ring
  simp_rw [eq]
  rw [shift A two x (fun a => ∑ z ∈ A, F a (x+z))]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  unfold F
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  rw [show x+(x+y)+(x+z)=x+y+z by rw [← add_assoc x x, two,zero_add,add_comm y,add_right_comm x z],
      show t+(x+y)=x+y+t by rw [add_comm t],
      show t+(x+z)=x+z+t by rw [add_comm t],
      show x+y+t+(x+z)=y+z+t by
        calc
          _ = x+x+(y+z+t) := by ac_rfl
          _ = _ := by rw [two,zero_add]]
  ring

end Faces

/-- Fixing one dependent vertex costs at most one value of a free variable. -/
lemma short (w : G) : ∑ x ∈ A, bit E (w+x) ≤ E.card := by
  let T := A.filter fun x => w+x ∈ E
  have he : (∑ x ∈ A, bit E (w+x)) = T.card := by
    unfold bit T
    rw [← sum_filter]
    simp
  rw [he]
  have hsub : T.image (w+·) ⊆ E := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  have hi := card_le_card hsub
  rwa [card_image_of_injective _ (show Function.Injective (w+·) from
    fun _ _ h => add_left_cancel h)] at hi

omit [AddCommGroup G] in
lemma lost (W : G → ℕ) (h : ∀ x ∈ A, x ∉ E → 1 ≤ W x) (a b c d : G) :
    bit A a * bit A b * bit A c * bit A d ≤
      W a * W b * W c * W d + bit E a + bit E b + bit E c + bit E d := by
  by_cases ha : a ∈ A
  · by_cases hb : b ∈ A
    · by_cases hc : c ∈ A
      · by_cases hd : d ∈ A
        · have base : bit A a * bit A b * bit A c * bit A d = 1 := by simp [bit,ha,hb,hc,hd]
          rw [base]
          by_cases ea : a ∈ E
          · rw [show bit E a = 1 by simp [bit,ea]]; omega
          by_cases eb : b ∈ E
          · rw [show bit E b = 1 by simp [bit,eb]]; omega
          by_cases ec : c ∈ E
          · rw [show bit E c = 1 by simp [bit,ec]]; omega
          by_cases ed : d ∈ E
          · rw [show bit E d = 1 by simp [bit,ed]]; omega
          have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (h a ha ea) (h b hb eb)) (h c hc ec)) (h d hd ed)
          omega
        simp [bit,hd]
      simp [bit,hc]
    simp [bit,hb]
  simp [bit,ha]

theorem exceptional (W : G → ℕ) (h : ∀ x ∈ A, x ∉ E → 1 ≤ W x) :
    complete A (bit A) ≤ complete A W + 4*E.card*A.card^3 := by
  have bound (x y : G) : (∑ z ∈ A, ∑ _t ∈ A, bit E (x+y+z)) ≤ A.card*E.card := by
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum]
    exact Nat.mul_le_mul_left _ (short A E _)
  have aux (x y z : G) :
      (∑ t ∈ A, bit A (x+y+z) * bit A (x+y+t) * bit A (x+z+t) * bit A (y+z+t)) ≤
      (∑ t ∈ A, W (x+y+z) * W (x+y+t) * W (x+z+t) * W (y+z+t)) +
      (∑ _t ∈ A, bit E (x+y+z)) + 3 * E.card := by
    have hb := sum_le_sum (s:=A) fun t _ => lost A E W h (x+y+z) (x+y+t) (x+z+t) (y+z+t)
    simp only [sum_add_distrib] at hb
    have := short A E (x+y)
    have := short A E (x+z)
    have := short A E (y+z)
    omega
  have row (x y : G) :
      (∑ z ∈ A, ∑ t ∈ A, bit A (x+y+z) * bit A (x+y+t) * bit A (x+z+t) * bit A (y+z+t)) ≤
      (∑ z ∈ A, ∑ t ∈ A, W (x+y+z) * W (x+y+t) * W (x+z+t) * W (y+z+t)) +
      4*A.card*E.card := by
    have hb := sum_le_sum (s:=A) fun z _ => aux x y z
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at hb
    have hh := bound x y
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hh
    rw [show 4*A.card*E.card = A.card*E.card + A.card*(3*E.card) by ring]
    omega
  have hb := sum_le_sum (s:=A) fun x _ => sum_le_sum (s:=A) fun y _ => row x y
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at hb
  unfold complete
  rwa [show A.card*(A.card*(4*A.card*E.card)) = 4*E.card*A.card^3 by ring] at hb

theorem sieve [Fintype G] (two : ∀ x : G, x+x = 0)
    (W : G → ℕ) (h : ∀ x ∈ A, x ∉ E → 1 ≤ W x) :
    ∑ a : G, ∑ c : G, faces A a c ^ 2 ≤ complete A W + 4*E.card*A.card^3 := by
  rw [basis A two]
  exact exceptional A E W h

/- Rational comparison for the explicit threshold in Proposition 3.
   T/D bounds 2^(1/16) from above and B/D bounds the contraction.
   Clearing denominators leaves the same two positive factors at
   every further bit. -/
namespace Numeric

def D : ℕ := 10^8
def T : ℕ := 104427379
def B : ℕ := 95385529

theorem rounded : 2*D^16 < T^16 ∧ 8*D^2 < 16*B^2 ∧
    43*D^4 < (16*B^2-8*D^2)^2 ∧ T*B < D^2 := by decide

def charge : ℕ := 8*(32^4-8^4)*T^1604*B^1601*2^1000
def room : ℕ := (15^4*(2^1000-8)-8*8^4*2^1000)*D^3205

/-- At b = 1604+j the contribution of the nonzero frequencies fits
    strictly below the budget remaining after the zero frequency and
    an exceptional term of at most 2^(-1000). -/
theorem threshold (j : ℕ) : charge * (T*B)^j < room * (D^2)^j := by
  have h : charge < room := by decide +kernel
  have hpos : 0 < (T*B)^j := Nat.pow_pos (by decide)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h hpos)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rounded.2.2.2.le j))

end Numeric

end BinaryCubes
