module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic

/-! A common difference budget for any finite number of disjoint
blocks in a set with distinct positive differences. -/
@[expose] public section
open Finset
namespace SidonErasures
variable {ι : Type} {D : Set ℕ} {I : Finset ι} {A W : ι → Finset ℕ} {B : Finset ℕ}

def Distinct (D : Set ℕ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a < b → c < d → b-a = d-c → a = c

def sums (P B : Finset ℕ) (z : ℕ) :=
  (P ×ˢ B).filter (fun x => x.1+x.2 = z)

def errors (P B U : Finset ℕ) :=
  ∑ z ∈ U, (sums P B z).offDiag.card

private lemma detail {u a z : ℕ} {P : Finset ℕ} (h : (a,u) ∈ sums P B z) :
    a ∈ P ∧ u ∈ B ∧ a+u = z :=
  ⟨(mem_product.mp (mem_filter.mp h).1).1, (mem_product.mp (mem_filter.mp h).1).2,
    (mem_filter.mp h).2⟩

private lemma unrepeatable (hd : Distinct D) {a b c d u v : ℕ}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd' : d ∈ D)
    (hn : (a,u) ≠ (b,v)) (h₁ : a+u = b+v) (h₂ : c+u = d+v) :
    a = c ∧ b = d := by
  have hne : u ≠ v := fun he => hn (Prod.ext (by change a=b;omega) he)
  rcases lt_or_gt_of_ne hne with h|h
  · have := hd _ hb _ ha _ hd' _ hc (by omega) (by omega) (by omega)
    omega
  have := hd _ ha _ hb _ hc _ hd' (by omega) (by omega) (by omega)
  omega

/-- Across all blocks an ordered pair of distinct shifts can be
responsible for at most one collision. -/
theorem common_budget (hd : Distinct D)
    (ha : ∀ i ∈ I, ∀ a ∈ A i, a ∈ D)
    (hs : ∀ i ∈ I, ∀ j ∈ I, ∀ a ∈ A i, a ∈ A j → i = j)
    (B : Finset ℕ) (W : ι → Finset ℕ) :
    (∑ i ∈ I, errors (A i) B (W i)) ≤ B.card * (B.card-1) := by
  let F (i : ι) := (W i).sigma (fun z => (sums (A i) B z).offDiag)
  have heq (i : ι) : errors (A i) B (W i) = (F i).card := (card_sigma _ _).symm
  simp_rw [heq]
  rw [← card_sigma, Nat.mul_sub, Nat.mul_one, ← offDiag_card]
  apply card_le_card_of_injOn (fun p => (p.2.2.1.2,p.2.2.2.2))
  · rintro ⟨i,z,⟨a,u⟩,b,v⟩ hp
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp (mem_sigma.mp (mem_sigma.mp hp).2).2
    have hx := detail hx
    have hy := detail hy
    exact mem_offDiag.mpr ⟨hx.2.1,hy.2.1,
      fun he => hn (Prod.ext (by change u=v at he;change a=b;omega) he)⟩
  rintro ⟨i,z,⟨a,u⟩,b,v⟩ hp ⟨j,w,⟨c,y⟩,d,x⟩ hq he
  change (u,v) = (y,x) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨hi,hp⟩ := mem_sigma.mp hp
  obtain ⟨hj,hq⟩ := mem_sigma.mp hq
  obtain ⟨h₁,h₂,hn⟩ := mem_offDiag.mp (mem_sigma.mp hp).2
  obtain ⟨h₃,h₄,_⟩ := mem_offDiag.mp (mem_sigma.mp hq).2
  have h₁ := detail h₁
  have h₂ := detail h₂
  have h₃ := detail h₃
  have h₄ := detail h₄
  obtain ⟨rfl,rfl⟩ := unrepeatable hd (ha i hi _ h₁.1) (ha i hi _ h₂.1)
    (ha j hj _ h₃.1) (ha j hj _ h₄.1) hn (h₁.2.2.trans h₂.2.2.symm) (h₃.2.2.trans h₄.2.2.symm)
  have : i = j := hs _ hi _ hj _ h₁.1 h₃.1
  subst j
  have : z = w := h₁.2.2.symm.trans h₃.2.2
  subst w
  rfl

theorem second_moment {P U : Finset ℕ} (hU : ∀ a ∈ P, ∀ b ∈ B, a+b ∈ U) :
    (∑ z ∈ U, (sums P B z).card^2) = errors P B U + P.card*B.card := by
  have h₁ : (∑ z ∈ U, (sums P B z).card) = P.card*B.card := by
    unfold sums
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem,card_product]
    intro x hx
    exact hU _ (mem_product.mp hx).1 _ (mem_product.mp hx).2
  have h₂ : (∑ z ∈ U, (sums P B z).card^2) = errors P B U + P.card*B.card := by
    have eq (s : Finset (ℕ × ℕ)) : s.card^2 = s.offDiag.card + s.card := by
      rw [offDiag_card,sq,Nat.sub_add_cancel (show s.card ≤ s.card*s.card by nlinarith)]
    simp_rw [eq]
    rw [sum_add_distrib,h₁]
    rfl
  exact h₂

theorem local_bound {P U : Finset ℕ} (hU : ∀ a ∈ P, ∀ b ∈ B, a+b ∈ U) :
    (P.card*B.card)^2 ≤ U.card * (errors P B U + P.card*B.card) := by
  have h₁ : (∑ z ∈ U, (sums P B z).card) = P.card*B.card := by
    unfold sums
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem,card_product]
    intro x hx
    exact hU _ (mem_product.mp hx).1 _ (mem_product.mp hx).2
  have h₂ := second_moment hU
  have hc := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℕ)) (fun z => (sums P B z).card)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,h₁,h₂] at hc
  exact hc

theorem simultaneous (hd : Distinct D)
    (ha : ∀ i ∈ I, ∀ a ∈ A i, a ∈ D)
    (hs : ∀ i ∈ I, ∀ j ∈ I, ∀ a ∈ A i, a ∈ A j → i = j)
    (hw : ∀ i ∈ I, ∀ a ∈ A i, ∀ b ∈ B, a+b ∈ W i) :
    ∃ e : ι → ℕ, (∑ i ∈ I, e i) ≤ B.card * (B.card-1) ∧
      ∀ i ∈ I, ((A i).card*B.card)^2 ≤
        (W i).card*(e i + (A i).card*B.card) :=
  ⟨fun i => errors (A i) B (W i),common_budget hd ha hs B W,fun i hi => local_bound (hw i hi)⟩

theorem one_block {P U : Finset ℕ} (hd : Distinct D) (ha : ∀ a ∈ P, a ∈ D)
    (hw : ∀ a ∈ P, ∀ b ∈ B, a+b ∈ U) :
    (P.card*B.card)^2 ≤ U.card*(B.card*(B.card-1) + P.card*B.card) := by
  have hb := common_budget (I:={0}) (A:=fun _ : ℕ => P) hd (fun _ _ => ha)
    (by simp) B (fun _ => U)
  rw [sum_singleton] at hb
  exact (local_bound hw).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hb _))


/-- The weights may depend on the original point. A majorant on
translated points makes collisions across blocks count as well. -/
theorem weighted {P U : Finset ℕ} (hd : Distinct D) (ha : ∀ a ∈ P, a ∈ D)
    (hw : ∀ a ∈ P, ∀ b ∈ B, a+b ∈ U) (c w : ℕ → ℝ)
    (hc : ∀ a ∈ P, 0 ≤ c a) (hm : ∀ a ∈ P, ∀ b ∈ B, c a ≤ w (a+b)) :
    ((B.card:ℝ) * ∑ a ∈ P, c a)^2 ≤ (∑ z ∈ U, (w z)^2) *
        ((B.card:ℝ) * (↑(B.card-1):ℝ) + P.card*(B.card:ℝ)) := by
  have hh : ∀ x ∈ P ×ˢ B, x.1+x.2 ∈ U :=
    fun x hx => hw _ (mem_product.mp hx).1 _ (mem_product.mp hx).2
  have hx : (B.card:ℝ) * ∑ a ∈ P, c a ≤
      ∑ z ∈ U, w z * ((sums P B z).card:ℝ) := by
    calc
      _ = ∑ x ∈ P ×ˢ B, c x.1 := by
        rw [sum_product,mul_sum]
        simp only [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ P ×ˢ B, w (x.1+x.2) := sum_le_sum fun _ h =>
        hm _ (mem_product.mp h).1 _ (mem_product.mp h).2
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to' (s:=P ×ˢ B) (t:=U) (g:=fun x : ℕ × ℕ => x.1+x.2) hh w]
        simp only [sums,sum_const,nsmul_eq_mul,mul_comm]
  have hb := common_budget (I:={0}) (A:=fun _ : ℕ => P) hd (fun _ _ => ha)
    (by simp) B (fun _ => U)
  rw [sum_singleton] at hb
  have h₂ : (∑ z ∈ U, (sums P B z).card^2) ≤ B.card*(B.card-1)+P.card*B.card :=
    (second_moment hw).trans_le (Nat.add_le_add_right hb _)
  have hp : 0 ≤ (B.card:ℝ) * ∑ a ∈ P, c a :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg hc)
  apply (pow_le_pow_left₀ hp hx 2).trans
  apply (sum_mul_sq_le_sq_mul_sq U w (fun z => ((sums P B z).card:ℝ))).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  exact_mod_cast h₂

end SidonErasures
