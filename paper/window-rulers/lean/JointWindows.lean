module

public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Signed pair recovery for lists with prescribed centres. -/
@[expose] public section
namespace JointWindows

variable {p : ℕ} [Fact p.Prime]

lemma two_ne_zero (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  have hh := ZMod.val_natCast_of_lt hp
  norm_num at hh
  intro he
  rw [he,ZMod.val_zero] at hh
  omega

lemma same (hp : 2 < p) {a b c d : ZMod p}
    (hs : a + b = c + d) (he : a^2 + b^2 = c^2 + d^2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h : 2 * ((a - c) * (a - d)) = 0 := by
    linear_combination he + (a-b-c-d)*hs
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (two_ne_zero hp)) with h|h
  · have e := sub_eq_zero.mp h
    rw [e] at hs
    exact Or.inl ⟨e,add_left_cancel hs⟩
  have e := sub_eq_zero.mp h
  rw [e,add_comm c d] at hs
  exact Or.inr ⟨e,add_left_cancel hs⟩

lemma mixed (hp : 2 < p) {a b c d : ZMod p}
    (hs : a + b = c + d) (hn : a + b ≠ 0) (he : a^2 - b^2 = c^2 - d^2) :
    a = c ∧ b = d := by
  have h : (a+b) * (2 * (a-c)) = 0 := by
    linear_combination he + (a+b-c+d)*hs
  have e := sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp h).resolve_left hn)).resolve_left (two_ne_zero hp))
  rw [e] at hs
  exact ⟨e,add_left_cancel hs⟩

def sign (s : Bool) : ℤ := if s then 1 else -1

/-- The flags distinguish the two endpoints even before proving their values distinct. -/
theorem signed (hp : 2 < p) {a b c d : ZMod p} {s t u v : Bool}
    (hs : a + b = c + d) (hn : a + b ≠ 0)
    (hb : sign s + sign t = sign u + sign v)
    (he : (sign s : ZMod p) * a^2 + sign t * b^2 =
      sign u * c^2 + sign v * d^2) :
    (a = c ∧ s = u ∧ b = d ∧ t = v) ∨ (a = d ∧ s = v ∧ b = c ∧ t = u) := by
  cases s <;> cases t <;> cases u <;> cases v <;>
    norm_num [sign] at hb <;> norm_num [sign] at he ⊢
  · apply same hp hs
    linear_combination -he
  · apply mixed hp hs hn
    linear_combination -he
  · apply mixed hp (hs.trans (add_comm _ _)) hn
    linear_combination -he
  · apply mixed hp (hs.trans (add_comm _ _)) hn
    linear_combination he
  · apply mixed hp hs hn
    linear_combination he
  · exact same hp hs he

lemma parity {a b c d A B C D : ℤ} {s t u v : Bool}
    (ha : 2 ∣ A - a) (hb : 2 ∣ B - b) (hc : 2 ∣ C - c) (hd : 2 ∣ D - d)
    (he : sign s*A + sign t*B = sign u*C + sign v*D) :
    2 ∣ a+b-(c+d) := by
  unfold sign at he
  split_ifs at he <;> omega

lemma unroll {l a b c d : ℤ} (hl : Odd l)
    (ha : 1 ≤ a ∧ a ≤ l) (hb : 1 ≤ b ∧ b ≤ l)
    (hc : 1 ≤ c ∧ c ≤ l) (hd : 1 ≤ d ∧ d ≤ l)
    (h₂ : 2 ∣ a+b-(c+d)) (hm : l ∣ a+b-(c+d)) : a+b = c+d := by
  obtain ⟨z,hz⟩ := hm
  rcases lt_trichotomy z 0 with h|h|h
  · by_cases he : z = -1
    · rw [he] at hz
      obtain ⟨w,hw⟩ := hl
      omega
    have := mul_le_mul_of_nonneg_left (show z ≤ -2 by omega) (show 0 ≤ l by omega)
    omega
  · rw [h] at hz
    omega
  by_cases he : z = 1
  · rw [he] at hz
    obtain ⟨w,hw⟩ := hl
    omega
  have := mul_le_mul_of_nonneg_left (show 2 ≤ z by omega) (show 0 ≤ l by omega)
  omega

variable {ι : Type*}

def Joint (x : ι → Bool → ℤ) : Prop :=
  ∀ a b c d s t u v, x a s + x b t = x c u + x d v →
    (a = c ∧ s = u ∧ b = d ∧ t = v) ∨ (a = d ∧ s = v ∧ b = c ∧ t = u)

/-- On a fixed window the affine projection excludes all equations except
those for which both the centre sum and the sign sum agree. Its remaining
digits give the signed label equation. These are the three inputs at h. -/
theorem decode (hp : 2 < p) {x : ι → Bool → ℤ} {r z w : ι → ℤ}
    (hi : Function.Injective (fun a => (r a : ZMod p)))
    (hn : ∀ a b, (r a : ZMod p) + r b ≠ 0)
    (hz : ∀ a, 2 ∣ z a - r a)
    (hq : ∀ a, (z a : ZMod p) = (r a : ZMod p)^2)
    (hu : ∀ a b c d, w a+w b=w c+w d → 2 ∣ r a+r b-(r c+r d) →
      (r a : ZMod p)+r b = r c+r d)
    (h : ∀ a b c d s t u v, x a s + x b t = x c u + x d v →
      w a+w b=w c+w d ∧ sign s+sign t=sign u+sign v ∧
      sign s*z a+sign t*z b=sign u*z c+sign v*z d) : Joint x := by
  intro a b c d s t u v he
  obtain ⟨hs,hb,hl⟩ := h a b c d s t u v he
  have hp₂ := parity (hz a) (hz b) (hz c) (hz d) hl
  have hc := congrArg (fun n : ℤ => (n : ZMod p)) hl
  simp only [Int.cast_mul,Int.cast_add,hq] at hc
  rcases signed hp (hu a b c d hs hp₂) (hn a b) hb hc with H|H
  · exact Or.inl ⟨hi H.1,H.2.1,hi H.2.2.1,H.2.2.2⟩
  exact Or.inr ⟨hi H.1,H.2.1,hi H.2.2.1,H.2.2.2⟩

def residue (l a : ℤ) : ℤ := 1 + a % l

def tag (p : ℕ) (l a : ℤ) : ℤ := residue l a ^ 2 % (2 * (p : ℤ))

lemma residue_bounds {l : ℤ} (hl : 0 < l) (a : ℤ) :
    1 ≤ residue l a ∧ residue l a ≤ l := by
  unfold residue
  have := Int.emod_nonneg a (ne_of_gt hl)
  have := Int.emod_lt_of_pos a hl
  omega

lemma residue_mod (l a : ℤ) : residue l a ≡ 1 + a [ZMOD l] := by
  apply Int.ModEq.add (Int.ModEq.refl _)
  show a % l % l = a % l
  exact Int.emod_emod_of_dvd a (dvd_refl _)

omit [Fact p.Prime] in
lemma tag_parity (l a : ℤ) : 2 ∣ tag p l a - residue l a := by
  let r := residue l a
  have hd : (2:ℤ) ∣ r^2-r := by
    rw [sq, ← mul_sub_one]
    rcases show (2:ℤ) ∣ r ∨ 2 ∣ r-1 from by omega with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right h _
  have he : r^2 % (2 * (p : ℤ)) % 2 = r^2 % 2 :=
    Int.emod_emod_of_dvd _ (dvd_mul_right _ _)
  show 2 ∣ r^2 % (2 * (p : ℤ)) - r
  omega

lemma tag_square (l a : ℤ) :
    (tag p l a : ZMod p) = (residue l a : ZMod p)^2 := by
  rw [← Int.cast_pow, ZMod.intCast_eq_intCast_iff_dvd_sub, ← Int.modEq_iff_dvd]
  exact Int.emod_emod_of_dvd _ (dvd_mul_left _ _)

/-- All algebraic steps on one window, starting at the output of the
projection argument. No condition on the absolute size of the centres. -/
theorem window {l : ℤ} (hl : 0 < l) (ho : Odd l) (hp : 2*l < (p : ℤ))
    {x : ι → Bool → ℤ} {w : ι → ℤ}
    (hw : Function.Injective w) (hd : ∀ a b, w a - w b < l)
    (h : ∀ a b c d s t u v, x a s + x b t = x c u + x d v →
      w a+w b=w c+w d ∧ sign s+sign t=sign u+sign v ∧
      sign s*tag p l (w a)+sign t*tag p l (w b) =
      sign u*tag p l (w c)+sign v*tag p l (w d)) : Joint x := by
  refine decode (r:=fun i => residue l (w i)) (z:=fun i => tag p l (w i))
    (p:=p) (by omega) ?_ ?_ (fun _ => tag_parity _ _) (fun _ => tag_square _ _) ?_ h
  · intro a b he
    have h₁ := residue_bounds hl (w a)
    have h₂ := residue_bounds hl (w b)
    have hm := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    have hr := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hm (by omega)
    have hq := (residue_mod l (w a)).symm
    rw [← sub_eq_zero.mp hr] at hq
    have hq' := Int.modEq_iff_dvd.mp (hq.trans (residue_mod l (w b)))
    have := hd a b
    have := hd b a
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hq' (by omega)
    apply hw
    omega
  · intro a b
    have h₁ := residue_bounds hl (w a)
    have h₂ := residue_bounds hl (w b)
    rw [← Int.cast_add]
    intro hz
    have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hm (by omega)
    omega
  intro a b c d he he'
  have h₁ := (residue_mod l (w a)).add (residue_mod l (w b))
  have h₂ := (residue_mod l (w c)).add (residue_mod l (w d))
  rw [show 1+w a+(1+w b) = 1+w c+(1+w d) by omega] at h₁
  have hg := Int.modEq_iff_dvd.mp (h₂.trans h₁.symm)
  have heq := unroll ho (residue_bounds hl _) (residue_bounds hl _)
    (residue_bounds hl _) (residue_bounds hl _) he' hg
  rw [← Int.cast_add, ← Int.cast_add, heq]

end JointWindows
