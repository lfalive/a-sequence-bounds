module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

/-! Modular Sidon sequences with independent translations on successive blocks. -/
@[expose] public section
open Finset
namespace SlidingSidon

variable {H p x a b c i j n d : ℕ} {u v : ℕ → ℕ}


def curve (p i : ℕ) := i*i%p

lemma small_arc {m a b : ℕ} (he : a ≡ b [MOD m]) (hl : a < b+m) (hr : b < a+m) :
    a = b :=
  le_antisymm (he.le_of_lt_add hl) (he.symm.le_of_lt_add hr)

lemma distinct (hp : H < p) (hl : x < b) (hu : b < x+H) :
    (x : ZMod p) ≠ (b : ZMod p) := by
  intro h
  exact hl.ne (small_arc ((ZMod.natCast_eq_natCast_iff ..).mp h) (by omega) (by omega))

lemma curve_pair (hp : p.Prime) (hlo : H < p) (hhi : p ≤ 2*H) (hw : 2 ≤ H)
    (hx : x < b) (hy : x < c) (hb : b < x+H) (hc : c < x+H)
    (he : x+a=b+c) :
    ¬(curve p x + curve p a ≡ curve p b + curve p c [MOD 4*H]) := by
  intro h
  have hm (t : ℕ) : curve p t < p := Nat.mod_lt _ hp.pos
  have hv := h.eq_of_lt_of_lt (by have := hm x;have := hm a;omega)
    (by have := hm b;have := hm c;omega)
  have hs := congrArg (Nat.cast : ℕ → ZMod p) hv
  simp only [curve,Nat.cast_add,ZMod.natCast_mod,Nat.cast_mul] at hs
  have ht := congrArg (Nat.cast : ℕ → ZMod p) he
  simp only [Nat.cast_add] at ht
  have htt : (a : ZMod p) = b+c-x := by rw [← ht];ring
  rw [htt] at hs
  have hz : (2 : ZMod p) * ((x:ZMod p)-b) * ((x:ZMod p)-c) = 0 := by
    linear_combination hs
  have : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2 : (2:ℕ) ≡ 0 [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using h0)
    have := h2.eq_of_lt_of_lt (by omega) hp.pos
    omega
  exact mul_ne_zero (mul_ne_zero htwo (sub_ne_zero.mpr (distinct hlo hx hb)))
    (sub_ne_zero.mpr (distinct hlo hy hc)) hz


def tag (H i : ℕ) := i/H%2
def base (H : ℕ) (u : ℕ → ℕ) (i : ℕ) :=
  1 + 4*i + 16*H*tag H i + 2*u (i/H)
def top (H p : ℕ) (v : ℕ → ℕ) (i : ℕ) :=
  curve p i + v (i/H)
def modulus (H : ℕ) := 64*H*(4*H)
def code (H p : ℕ) (u v : ℕ → ℕ) (i : ℕ) :=
  base H u i + 64*H*top H p v i

lemma nearby (hw : 2 ≤ H) (hs : x ≤ i) (hu : i < x+H) :
    x/H ≤ i/H ∧ i/H ≤ x/H+1 := by
  have hm : i/H ≤ (x+H)/H := Nat.div_le_div_right hu.le
  rw [Nat.add_div_right _ (by omega)] at hm
  exact ⟨Nat.div_le_div_right hs,hm⟩

lemma aligned (hw : 2 ≤ H)
    (ha : x ≤ a) (hb : x ≤ b) (hc : x ≤ c)
    (ha' : a < x+H) (hb' : b < x+H) (hc' : c < x+H)
    (h : tag H x+tag H a=tag H b+tag H c) (w : ℕ → ℕ) :
    w (x/H) + w (a/H) = w (b/H) + w (c/H) := by
  have h1 := nearby hw ha ha'
  have h2 := nearby hw hb hb'
  have h3 := nearby hw hc hc'
  unfold tag at h
  have hg : (x/H=b/H ∧ a/H=c/H) ∨ (x/H=c/H ∧ a/H=b/H) := by omega
  rcases hg with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [hx,hy]
  rw [hx,hy,add_comm]

lemma tag_range (H i : ℕ) : 16*H*tag H i ≤ 16*H := by
  have := Nat.mul_le_mul_left (16*H) (show tag H i ≤ 1 by unfold tag;omega)
  rwa [Nat.mul_one] at this

lemma gap (_hw : 2 ≤ H)
    (h : 16*H*x < 16*H*a + 16*H) : x ≤ a := by
  by_contra! ht
  have := Nat.mul_le_mul_left (16*H) (show a+1 ≤ x by omega)
  rw [Nat.mul_add,Nat.mul_one] at this
  omega

/-- Low bits recover the total index and the multiset of the two block
numbers. Comparing shifted columns amounts to adding d times the opposite sum. -/
lemma unpack (hw : 2 ≤ H) (hu : ∀ t, u t < 2*H)
    (ha : x ≤ a) (hb : x ≤ b) (hc : x ≤ c)
    (ha' : a < x+H) (hb' : b < x+H) (hc' : c < x+H)
    (hd : d ≤ 8 ∧ d ≠ 4)
    (he : base H u x + base H u a + d*(b+c) ≡
        base H u b + base H u c + d*(x+a) [MOD 64*H]) :
    x+a=b+c ∧ tag H x+tag H a=tag H b+tag H c := by
  have h1 := tag_range H x
  have h2 := tag_range H a
  have h3 := tag_range H b
  have h4 := tag_range H c
  have u1 := hu (x/H)
  have u2 := hu (a/H)
  have u3 := hu (b/H)
  have u4 := hu (c/H)
  unfold base at he
  have he' := small_arc he (by have := hd.1; interval_cases d <;> omega)
    (by have := hd.1; interval_cases d <;> omega)
  have hh : tag H x+tag H a=tag H b+tag H c := by
    apply le_antisymm <;> apply gap hw <;>
      simp only [Nat.mul_add] <;> (have := hd.1; interval_cases d <;> omega)
  have hv := aligned hw ha hb hc ha' hb' hc' hh u
  have hy := congrArg (16*H * ·) hh
  simp only [Nat.mul_add] at hy
  exact ⟨by have := hd.1; interval_cases d <;> omega,hh⟩


lemma low_part (H p : ℕ) (u v : ℕ → ℕ) (i : ℕ) :
    code H p u v i ≡ base H u i [MOD 64*H] := by
  unfold code
  rw [Nat.add_modulus_mul_modEq_iff]

lemma rigid (hp : p.Prime) (hlo : H < p) (hhi : p ≤ 2*H) (hw : 2 ≤ H)
    (hu : ∀ t, u t < 2*H)
    (ha : x ≤ a) (hb : x < b) (hc : x < c)
    (ha' : a < x+H) (hb' : b < x+H) (hc' : c < x+H)
    (hd : d ≤ 8 ∧ d ≠ 4) :
    ¬(code H p u v x + code H p u v a + d*(b+c) ≡
      code H p u v b + code H p u v c + d*(x+a) [MOD modulus H]) := by
  intro he
  have hl := ((low_part H p u v x).add (low_part H p u v a)).add_right (d*(b+c))
  have hr := ((low_part H p u v b).add (low_part H p u v c)).add_right (d*(x+a))
  have hh := hl.symm.trans ((he.of_dvd (dvd_mul_right (64*H) (4*H))).trans hr)
  obtain ⟨hs,ht⟩ := unpack hw hu ha hb.le hc.le ha' hb' hc' hd hh
  have bal := aligned hw ha hb.le hc.le ha' hb' hc' ht
  have hbb : base H u x + base H u a = base H u b + base H u c := by
    unfold base
    have ht' := congrArg (16*H * ·) ht
    simp only [Nat.mul_add] at ht'
    have := bal u
    omega
  rw [hs] at he
  have he' := Nat.ModEq.add_right_cancel' (d*(b+c)) he
  unfold code at he'
  rw [add_add_add_comm,add_add_add_comm (base H u b),hbb,← Nat.mul_add,← Nat.mul_add] at he'
  have hv := Nat.ModEq.mul_left_cancel' (by omega : 64*H ≠ 0)
    (Nat.ModEq.add_left_cancel' _ he')
  unfold top at hv
  rw [add_add_add_comm,add_add_add_comm (curve p b),bal v] at hv
  exact curve_pair hp hlo hhi hw hb hc hb' hc' hs (Nat.ModEq.add_right_cancel' _ hv)

variable {z t : ℕ × ℕ}

def offsets (H : ℕ) := range (2*H) ×ˢ range (4*H)

def label (H p i : ℕ) (z : ℕ × ℕ) :=
  code H p (fun _ => z.1) (fun _ => z.2) i

lemma size (H : ℕ) : (offsets H).card = 8*H^2 := by
  rw [offsets,card_product,card_range,card_range]
  ring

lemma coords (hz : z ∈ offsets H) : z.1 < 2*H ∧ z.2 < 4*H := by
  simpa only [offsets,mem_product,mem_range] using hz

lemma odd_label (H p i : ℕ) (z : ℕ × ℕ) : label H p i z % 2 = 1 := by
  unfold label code base
  simp only [mul_assoc]
  omega

lemma independent (hz : z ∈ offsets H) (ht : t ∈ offsets H)
    (he : label H p i z ≡ label H p i t [MOD modulus H]) : z=t := by
  obtain ⟨hz1,hz2⟩ := coords hz
  obtain ⟨ht1,ht2⟩ := coords ht
  have hh := ((low_part H p (fun _ => z.1) (fun _ => z.2) i).symm.trans
    (he.of_dvd (dvd_mul_right (64*H) (4*H)))).trans
    (low_part H p (fun _ => t.1) (fun _ => t.2) i)
  dsimp only [base] at hh
  have h1 := small_arc (Nat.ModEq.add_left_cancel' _ hh) (by omega) (by omega)
  have hfst : z.1=t.1 := by omega
  dsimp only [label,code,base,top] at he
  rw [hfst] at he
  have h2 := Nat.ModEq.mul_left_cancel' (by omega : 64*H ≠ 0)
    (Nat.ModEq.add_left_cancel' _ he)
  exact Prod.ext hfst ((Nat.ModEq.add_left_cancel' _ h2).eq_of_lt_of_lt hz2 ht2)


def separated (H d M : ℕ) (f : ℕ → ℕ) :=
  ∀ x a b c, x ≤ a → x < b → x < c → a < x+H → b < x+H → c < x+H →
    ¬(f x + f a + d*(b+c) ≡ f b + f c + d*(x+a) [MOD M])

/-- The block choices need no agreement, even on neighbouring blocks. -/
theorem translated (hp : p.Prime) (hlo : H < p) (hhi : p ≤ 2*H) (hw : 2 ≤ H)
    (w : ℕ → ℕ × ℕ) (hs : ∀ j, w j ∈ offsets H) (hd : d ≤ 8 ∧ d ≠ 4) :
    separated H d (modulus H) (fun i => label H p i (w (i/H))) := by
  intro x a b c ha hb hc ha' hb' hc'
  exact rigid (u:=fun j => (w j).1) (v:=fun j => (w j).2) hp hlo hhi hw
    (fun j => (coords (hs j)).1) ha hb hc ha' hb' hc' hd

theorem existence (hw : 2 ≤ H) : ∃ p, H < p ∧ p ≤ 2*H ∧ p.Prime ∧
    ∀ w : ℕ → ℕ × ℕ, (∀ j, w j ∈ offsets H) → ∀ d : ℕ, d ≤ 8 → d ≠ 4 →
    separated H d (modulus H) (fun i => label H p i (w (i/H))) := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul H (by omega)
  exact ⟨p,hl,hu,hp,fun w hs _ hd hn => translated hp hl hu hw w hs ⟨hd,hn⟩⟩

end SlidingSidon
