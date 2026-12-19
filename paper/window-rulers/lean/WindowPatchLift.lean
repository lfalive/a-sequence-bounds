import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section
namespace WindowPatches

variable {ι : Type} {p : ℕ} [Fact p.Prime] {a b : ℤ} {S : Finset ι}

/-- Row label r, common scale g and the lifted square differences x,y.
The larger of the two coprime steps is a in absolute value. -/
structure Scheme (S : Finset ι) (p : ℕ) (a b : ℤ) where
  r : ι → ZMod p
  g : ι → ZMod p
  x : ι → ℤ
  y : ι → ℤ
  row : ∀ i ∈ S, ∀ j ∈ S, g i = g j → r i = r j → i = j
  sx : ∀ i ∈ S, (x i : ZMod p) = r i ^ 2 - (r i - a*g i)^2
  sy : ∀ i ∈ S, (y i : ZMod p) = r i ^ 2 - (r i - b*g i)^2
  hx : ∀ i ∈ S, (x i).natAbs < 2*p
  hy : ∀ i ∈ S, (y i).natAbs < 2*p
  scale : ∀ i ∈ S, g i ≠ 0
  unit : (a : ZMod p) * b * ((b : ZMod p)-a) ≠ 0
  odd : (2 : ZMod p) ≠ 0
  primeSteps : IsCoprime a b
  step : b.natAbs ≤ a.natAbs
  height : a.natAbs < p
  pos : 0 < a.natAbs

namespace Scheme
variable (F : Scheme S p a b)
def det (i : ι) := b * F.x i - a * F.y i
def bin (i : ι) := (F.x i + 2*p).toNat / a.natAbs

theorem reduce (i : ι) (hi : i ∈ S) : (F.det i : ZMod p) =
    (a : ZMod p) * b * ((b : ZMod p)-a) * F.g i^2 := by
  unfold det
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,F.sx i hi,F.sy i hi]
  ring

theorem positive (i : ι) (hi : i ∈ S) : 0 < (F.det i).natAbs := by
  by_contra! h
  have e : F.det i = 0 := by omega
  have z := F.reduce i hi
  rw [e,Int.cast_zero] at z
  exact mul_ne_zero F.unit (pow_ne_zero _ (F.scale i hi)) z.symm

omit [Fact p.Prime] in
theorem size (i : ι) (hi : i ∈ S) : (F.det i).natAbs ≤ 4*p*a.natAbs := by
  unfold det
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul F.step (F.hx i hi).le)
    (Nat.mul_le_mul_left _ (F.hy i hi).le)).trans_eq (by ring)

omit [Fact p.Prime] in
theorem bin_mem (i : ι) (hi : i ∈ S) : F.bin i ∈ range (4*p/a.natAbs+1) := by
  rw [mem_range,bin]
  apply Nat.lt_succ_of_le
  exact Nat.div_le_div_right (by have := F.hx i hi;omega)

omit [Fact p.Prime] in
theorem bin_lift {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hd : F.det i = F.det j) (he : F.bin i = F.bin j) : F.x i = F.x j := by
  have hm : a ∣ b * (F.x i - F.x j) := by
    refine ⟨F.y i - F.y j,?_⟩
    unfold det at hd
    linear_combination hd
  have hy := Int.natAbs_dvd_natAbs.mpr (F.primeSteps.dvd_of_dvd_mul_left hm)
  let l := (F.x i + 2*p).toNat
  let h := (F.x j + 2*p).toNat
  change l / a.natAbs = h / a.natAbs at he
  have hm₁ := Nat.mul_div_le l a.natAbs
  have hm₂ := Nat.mul_div_le h a.natAbs
  have hm₃ := Nat.lt_mul_div_succ l F.pos
  have hm₄ := Nat.lt_mul_div_succ h F.pos
  rw [he] at hm₁ hm₃
  rw [Nat.mul_add,Nat.mul_one] at hm₃ hm₄
  have hi' := F.hx i hi
  have hj' := F.hx j hj
  by_contra hn
  have hh := Nat.le_of_dvd (show 0 < (F.x i - F.x j).natAbs by omega) hy
  dsimp [l,h] at *
  omega

theorem unique_row {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hd : F.det i = F.det j) (he : F.bin i = F.bin j) (hg : F.g i = F.g j) : i = j := by
  apply F.row i hi j hj hg
  have hx : (F.x i : ZMod p) = F.x j := by rw [F.bin_lift hi hj hd he]
  rw [F.sx i hi,F.sx j hj,hg] at hx
  have ha : (a : ZMod p) ≠ 0 := by
    intro h
    exact F.unit (by rw [h,zero_mul,zero_mul])
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero F.odd ha) (F.scale j hj))
  linear_combination hx

theorem fixed_bin (D : ℤ) (j : ℕ) :
    ((S.filter fun i => F.det i = D).filter fun i => F.bin i = j).card ≤ 2 := by
  let U := (S.filter fun i => F.det i = D).filter fun i => F.bin i = j
  have mem (i : ι) (h : i ∈ U) : i ∈ S ∧ F.det i = D ∧ F.bin i = j := by
    simpa only [U,mem_filter,and_assoc] using h
  rcases U.eq_empty_or_nonempty with h|⟨i,hi⟩
  · change U.card ≤ 2
    simp [h]
  obtain ⟨hi',hi₁,_⟩ := mem i hi
  have hm : Set.MapsTo F.g ↑U ↑({F.g i,-F.g i} : Finset (ZMod p)) := by
    intro l hl
    obtain ⟨hl',hl₁,_⟩ := mem l hl
    have hd : (F.det l : ZMod p) = F.det i := by rw [hl₁,hi₁]
    rw [F.reduce l hl',F.reduce i hi'] at hd
    have hs := sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ F.unit hd)
    simpa only [mem_coe,mem_insert,mem_singleton] using hs
  apply le_trans _ (card_le_two (a:=F.g i) (b:=-F.g i))
  apply card_le_card_of_injOn F.g hm
  intro u hu v hv hg
  obtain ⟨hu',hu₁,hu₂⟩ := mem u hu
  obtain ⟨hv',hv₁,hv₂⟩ := mem v hv
  exact F.unique_row hu' hv' (hu₁.trans hv₁.symm) (hu₂.trans hv₂.symm) hg

theorem fixed_det (D : ℤ) :
    (S.filter fun i => F.det i = D).card ≤ 2*(4*p/a.natAbs+1) := by
  have hm : ∀ i ∈ S.filter (fun l => F.det l = D), F.bin i ∈ range (4*p/a.natAbs+1) :=
    fun i hi => F.bin_mem i (mem_filter.mp hi).1
  simpa only [card_range] using
    card_le_mul_card_image_of_maps_to hm 2 (fun j _ => F.fixed_bin D j)

theorem fixed_abs (D : ℕ) :
    (S.filter fun i => (F.det i).natAbs = D).card ≤ 4*(4*p/a.natAbs+1) := by
  let A := S.filter fun i => F.det i = D
  let B := S.filter fun i => F.det i = -(D:ℤ)
  have h : (S.filter fun i => (F.det i).natAbs = D) ⊆ A ∪ B := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    simp only [mem_union,A,B,mem_filter,hi,true_and]
    omega
  apply (card_le_card h).trans
  exact (card_union_le A B).trans ((Nat.add_le_add (F.fixed_det D)
    (F.fixed_det (-(D:ℤ)))).trans_eq (by ring))

theorem fixed_div (Q d : ℕ) (hd : 0 < d) :
    (S.filter fun i => Nat.gcd (F.det i).natAbs Q = d).card * d ≤ 80*p^2 := by
  let A := S.filter fun i => Nat.gcd (F.det i).natAbs Q = d
  let H := 4*p*a.natAbs
  let g := fun i => (F.det i).natAbs/d - 1
  have hv (i : ι) (hi : i ∈ A) : d ∣ (F.det i).natAbs := by
    rw [← (mem_filter.mp hi).2]
    exact Nat.gcd_dvd_left _ _
  have hm : ∀ i ∈ A, g i ∈ range (H/d) := by
    intro i hi
    have h₁ := (mem_filter.mp hi).1
    have h₂ := F.positive i h₁
    have h₃ : (F.det i).natAbs/d ≤ H/d := Nat.div_le_div_right (F.size i h₁)
    have h₄ := Nat.div_pos (Nat.le_of_dvd h₂ (hv i hi)) hd
    rw [mem_range]
    unfold g
    omega
  have hf (j : ℕ) (_ : j ∈ range (H/d)) :
      (A.filter fun i => g i = j).card ≤ 4*(4*p/a.natAbs+1) := by
    apply le_trans _ (F.fixed_abs (d*(j+1)))
    apply card_le_card
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have h₁ := (mem_filter.mp hi).1
    have h₂ := Nat.div_pos (Nat.le_of_dvd (F.positive i h₁) (hv i hi)) hd
    apply mem_filter.mpr
    refine ⟨h₁,?_⟩
    unfold g at he
    rw [show j+1 = (F.det i).natAbs/d by omega]
    exact (Nat.mul_div_cancel' (hv i hi)).symm
  have hc := card_le_mul_card_image_of_maps_to hm _ hf
  rw [card_range] at hc
  have hl : a.natAbs * (4*p/a.natAbs+1) ≤ 5*p := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_div_le (4*p) a.natAbs
    have := F.height
    omega
  calc
    _ ≤ 4 * (4*p/a.natAbs+1) * (H/d) * d := Nat.mul_le_mul_right _ hc
    _ = 4 * (4*p/a.natAbs+1) * (H/d*d) := by ring
    _ ≤ 4 * (4*p/a.natAbs+1) * H :=
      Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = 16*p*(a.natAbs * (4*p/a.natAbs+1)) := by unfold H;ring
    _ ≤ 16*p*(5*p) := Nat.mul_le_mul_left _ hl
    _ = _ := by ring

/-- The entire gcd mass for a fixed coprime ratio, including both signs. -/
theorem gcd_sum (Q : ℕ) (hq : 0 < Q) :
    ∑ i ∈ S, Nat.gcd (F.det i).natAbs Q ≤ 80*p^2 * Q.divisors.card := by
  let g := fun i => Nat.gcd (F.det i).natAbs Q
  have hm : ∀ i ∈ S, g i ∈ Q.divisors := fun _ _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hq.ne'⟩
  rw [← sum_fiberwise_of_maps_to hm g]
  calc
    _ ≤ ∑ _d ∈ Q.divisors, 80*p^2 := by
      apply sum_le_sum
      intro d hd
      have hp := Nat.pos_of_mem_divisors hd
      have he : ∑ i ∈ S with g i = d, g i =
          ∑ _i ∈ S with g _i = d, d :=
        sum_congr rfl fun i hi => (mem_filter.mp hi).2
      rw [he,sum_const,smul_eq_mul]
      exact F.fixed_div Q d hp
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

end Scheme
end WindowPatches
