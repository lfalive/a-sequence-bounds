module

public import MarkVariance
public import Mathlib.Tactic.Linarith

/-! An integer quadratic majorant for translations with too few available marks. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SlidingSidon.Marker

variable {p H i j n x y z t : ℕ}
variable [Fact p.Prime]

variable [NeZero (p-1)] {e : Colour p → ℕ} {g : Colour p}
variable {k : ℕ} {B : Finset (Space p)}

def shut (H : ℕ) (e : Colour p → ℕ) (B : Finset (Space p)) :=
  univ.filter fun t => (menu e B t).card < H

def bill (H k : ℕ) := (k+1-H)*(k+2-H)

lemma bar (hk : H ≤ k) (a : ℕ) :
    (if a < H then bill H k else 0) + (2*k+1)*a ≤ a^2+k*(k+1) := by
  split
  next h =>
    have h₁ : k+1-H ≤ k-a := by omega
    have h₂ : k+2-H ≤ k+1-a := by omega
    have hi : (k-a)*(k+1-a)+(2*k+1)*a = a^2+k*(k+1) := by
      have ht : a≤k := by omega
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ht
      subst k
      rw [Nat.add_sub_cancel_left,add_assoc a u,Nat.add_sub_cancel_left]
      ring
    exact (Nat.add_le_add_right (Nat.mul_le_mul h₁ h₂) _).trans hi.le
  rw [zero_add]
  rcases le_or_gt a k with h|h
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ a from h)
  nlinarith

lemma penalty (hk : H ≤ k) (e : Colour p → ℕ) (B : Finset (Space p)) :
    (shut H e B).card*bill H k+(2*k+1)*((p-1)*B.card) ≤
      (∑ t, (menu e B t).card^2)+(p-1)*p*(k*(k+1)) := by
  have hu := sum_le_sum (s:=univ) (fun t _ => bar hk (menu e B t).card)
  rw [sum_add_distrib,sum_add_distrib, ←sum_filter, sum_const, sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,Nat.cast_id,←mul_sum,total,card_univ,ssize] at hu
  exact hu

theorem moment (he : ∀ x, g^(e x)=x) (hk : H ≤ k) (hb : B.card = p*k)
    (hl : k ≤ p-1) :
    (p-1)*((shut H e B).card*bill H k) ≤ p^2*k*(p-1-k) := by
  have ha := entries B Prod.fst
  have hh := entries B Prod.snd
  rw [ZMod.card,hb] at ha hh
  have ht := estimate he B
  have hu := penalty hk e B
  rw [hb] at ht hu
  have hhp : p*k^2 ≤ (hits B Prod.snd).card := by
    apply Nat.le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
    exact le_trans (le_of_eq (by ring)) hh
  have hp := (Fact.out : p.Prime).pos
  have hw : p^2*k*(p-1-k)+p^2*k*k = p^2*k*(p-1) := by
    rw [←mul_add,Nat.sub_add_cancel hl]
  apply Nat.le_of_add_le_add_right (b:=p^2*k*k)
  rw [hw]
  have hc : (p-1)*((shut H e B).card*bill H k +
      (2*k+1)*((p-1)*(p*k)) + (hits B Prod.fst).card + p*k^2) ≤
      (p-1)*((p*k)^2+p*(p*k)+(p-1)*p*(k*(k+1))) := by
    apply Nat.mul_le_mul_left
    omega
  have eq : p-1+1=p := by omega
  have reduce (p m q y : ℕ) (eq : m+1=p)
      (ha : (p*k)^2 ≤ m*y)
      (hc : m*(q+(2*k+1)*(m*(p*k))+y+p*k^2) ≤
        m*((p*k)^2+p*(p*k)+m*p*(k*(k+1)))) :
      m*q+p^2*k*k ≤ p^2*k*m := by
    subst p
    nlinarith only [hc,ha]
  exact reduce p (p-1) _ _ eq ha hc

end SlidingSidon.Marker
