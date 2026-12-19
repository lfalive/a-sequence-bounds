module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Coordinating translations of consecutive blocks.
The forbidden jumps are centred on 0 and 16H in the circle of length 32H.
We prove the expansion inequality and the sufficiency part of the recursion.
The infinite version lifts a compatible path to actual translation indices.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SlidingSidon.Profile

variable {H x y t s r q u v w : ℕ} {e d : Bool}
variable {S T : Finset ℕ}

def Allowed (H g : ℕ) :=
  (4*H ≤ g ∧ g ≤ 14*H) ∨ (18*H ≤ g ∧ g ≤ 28*H)

def Step (H : ℕ) (w : ℕ → ℕ) :=
  ∀ j, ∃ g t, Allowed H g ∧ w (j+1)=w j + g + 32*H*t

def space (H : ℕ) := 32*H*(4*H)

lemma same_mod {m : ℕ} (h : x = y) : x ≡ y [MOD m] := by rw [h]
lemma lap {m x : ℕ} : x+m ≡ x [MOD m] := Nat.add_mod_right x m

def away (H x y : ℕ) := ∃ g, Allowed H g ∧ y ≡ x+g [MOD 32*H]
def half (H : ℕ) (e : Bool) := if e then 16*H else 0
def lift (H r x : ℕ) (e : Bool) (u : ℕ) :=
  x+8*H ≡ r+half H e+u [MOD 32*H]

lemma flip (h : away H x y) : away H y x := by
  obtain ⟨g,hg,h⟩ := h
  unfold Allowed at hg
  refine ⟨32*H-g,by unfold Allowed; omega,?_⟩
  apply Nat.ModEq.symm
  apply (h.add_right _).trans
  rw [show x+g+(32*H-g)=x+32*H by omega]
  exact lap

lemma close (hw : 2 ≤ H) (h : ¬away H x y) :
    ∃ e u, 4*H < u ∧ u < 12*H ∧ lift H x y e u := by
  let g := (y+32*H-x%(32*H))%(32*H)
  have ht : x%(32*H) < 32*H := Nat.mod_lt _ (by omega)
  have he : y ≡ x+g [MOD 32*H] := by
    have hh : x + g ≡ x%(32*H)+(y+32*H-x%(32*H)) [MOD 32*H] :=
      (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
    rw [show x%(32*H)+(y+32*H-x%(32*H))=y+32*H by omega] at hh
    exact lap.symm.trans hh.symm
  have hh : g < 32*H := Nat.mod_lt _ (by omega)
  have hn : ¬Allowed H g := fun hg => h ⟨g,hg,he⟩
  unfold Allowed at hn
  rcases (show g < 4*H ∨ (14*H < g ∧ g < 18*H) ∨ 28*H < g by omega) with h|h|h
  · refine ⟨false,g+8*H,by omega,by omega,?_⟩
    simpa [lift,half,add_assoc] using he.add_right (8*H)
  · refine ⟨true,g-8*H,by omega,by omega,?_⟩
    unfold lift
    rw [show x+half H true+(g-8*H)=x+g+8*H by simp [half]; omega]
    exact he.add_right _
  · refine ⟨false,g-24*H,by omega,by omega,?_⟩
    unfold lift
    apply (he.add_right _).trans
    rw [show x+g+8*H=x+half H false+(g-24*H)+32*H by simp [half];omega]
    exact lap

lemma combine (ht : lift H r t e u) (hs : lift H t s d v)
    (hu : 4*H < u) (hv : 4*H < v) :
    lift H r s (xor e d) (u+v-8*H) := by
  unfold lift at *
  apply Nat.ModEq.add_right_cancel' (8*H)
  apply (hs.add_right _).trans
  rw [show t+half H d+v+8*H=t+8*H+(half H d+v) by omega]
  apply (ht.add_right _).trans
  cases e <;> cases d <;> simp [half]
  · exact same_mod (by omega)
  · exact same_mod (by omega)
  · exact same_mod (by omega)
  · apply Nat.ModEq.trans _ lap
    exact same_mod (by omega)

lemma same_point (hx : lift H r x e u) (hy : lift H r y e u)
    (hx' : x < 32*H) (hy' : y < 32*H) : x=y :=
  (Nat.ModEq.add_right_cancel' _ (Nat.ModEq.trans hx (Nat.ModEq.symm hy))).eq_of_lt_of_lt hx' hy'

lemma forced {g : ℕ} (hx : lift H r x e u) (hy : lift H r y d v)
    (hg : Allowed H g)
    (he : half H d + v ≡ half H e + u + g [MOD 32*H]) : away H x y := by
  refine ⟨g,hg,?_⟩
  apply Nat.ModEq.add_right_cancel' (8*H)
  apply hy.trans
  have ht := he.add_left r
  simp only [← add_assoc] at ht
  rw [show x+g+8*H=x+8*H+g by omega]
  exact ht.trans (hx.symm.add_right _)

def radius (H : ℕ) (e d : Bool) := if e=d then 4*H else 2*H

lemma signed (hx : lift H r x e u) (hy : lift H r y d v)
    (hd : v < u + 12*H) (h : ¬away H x y) : v < u+radius H e d := by
  by_contra hn
  apply h
  cases e <;> cases d <;> simp [radius] at hn
  · apply forced hx hy (g:=v-u) (by unfold Allowed; omega)
    apply same_mod
    simp [half]
    omega
  · apply forced hx hy (g:=16*H+v-u) (by unfold Allowed; omega)
    apply same_mod
    simp [half]
    omega
  · apply forced hx hy (g:=16*H+v-u) (by unfold Allowed; omega)
    apply Nat.ModEq.trans lap.symm
    apply same_mod
    simp [half]
    omega
  · apply forced hx hy (g:=v-u) (by unfold Allowed; omega)
    apply same_mod
    simp [half]
    omega


lemma interlaced (ha : S.Nonempty) (hb : T.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ T, x < y+r ∧ y < x+r) : S.card + T.card ≤ 2*r := by
  obtain ⟨a,ha,ha'⟩ := exists_min_image S id ha
  obtain ⟨b,hb,hb'⟩ := exists_min_image T id hb
  have h₀ := h _ ha _ hb
  have hs : S ⊆ Ico a (b+r) :=
    fun x hx => mem_Ico.mpr ⟨ha' x hx, (h x hx b hb).1⟩
  have ht : T ⊆ Ico b (a+r) :=
    fun y hy => mem_Ico.mpr ⟨hb' y hy, (h a ha y hy).2⟩
  have h₁ := card_le_card hs
  have h₂ := card_le_card ht
  rw [Nat.card_Ico] at h₁ h₂
  omega

def row (H r : ℕ) (S : Finset ℕ) (e : Bool) (a b : ℕ) :=
  (Ioo a b).filter fun u => ∃ x ∈ S, lift H r x e u

def west (H r : ℕ) (S : Finset ℕ) (e : Bool) := row H r S e 0 (16*H)
def east (H r : ℕ) (T : Finset ℕ) (d : Bool) := row H r T d (4*H) (12*H)

lemma limits (hc : ∀ x ∈ S, ∀ y ∈ T, ¬away H x y)
    (hs : (west H r S e).Nonempty) (ht : (east H r T d).Nonempty) :
    (west H r S e).card + (east H r T d).card ≤ 2*radius H e d := by
  refine interlaced hs ht ?_
  intro u hu v hv
  obtain ⟨hu,x,hx,hl⟩ := mem_filter.mp hu
  obtain ⟨hv,y,hy,hm⟩ := mem_filter.mp hv
  have hxv := mem_Ioo.mp hu
  have hyv := mem_Ioo.mp hv
  have h := hc x hx y hy
  have he : radius H e d = radius H d e := by simp [radius,eq_comm]
  refine ⟨?_,signed hl hm (by omega) h⟩
  rw [he]
  exact signed hm hl (by omega) (fun hh => h (flip hh))

lemma cover {a b : ℕ} (hs : S ⊆ range (32*H))
    (h : ∀ x ∈ S, ∃ e u, a < u ∧ u < b ∧ lift H r x e u) :
    S.card ≤ (row H r S false a b).card+(row H r S true a b).card := by
  let T (e : Bool) := S.filter fun x => ∃ u, a < u ∧ u < b ∧ lift H r x e u
  have hc : S ⊆ T false ∪ T true := by
    intro x hx
    obtain ⟨e,he⟩ := h x hx
    cases e
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,he⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx,he⟩))
  have he (e : Bool) : (T e).card ≤ (row H r S e a b).card := by
    have hh (x) (hx : x ∈ T e) := (mem_filter.mp hx).2
    choose! f hf using hh
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨ha,hb,hl⟩ := hf x hx
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨ha,hb⟩,x,(mem_filter.mp hx).1,hl⟩
    intro x hx y hy eq
    have hv := (hf x hx).2.2
    rw [eq] at hv
    exact same_point hv (hf y hy).2.2 (mem_range.mp (hs (mem_filter.mp hx).1))
      (mem_range.mp (hs (mem_filter.mp hy).1))
  exact (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add (he _) (he _)))

lemma four {a b c d s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hl : s ≤ a+b) (hr : t ≤ c+d)
    (hac : 0 < a → 0 < c → a+c ≤ 8*H)
    (had : 0 < a → 0 < d → a+d ≤ 4*H)
    (hbc : 0 < b → 0 < c → b+c ≤ 4*H)
    (hbd : 0 < b → 0 < d → b+d ≤ 8*H) :
    s+t+min s t ≤ 12*H := by omega

/-- Sharp upper envelope of mutually incompatible low digits. -/
theorem incompatible (hw : 2 ≤ H)
    (hs : S ⊆ range (32*H)) (ht : T ⊆ range (32*H))
    (hs' : S.Nonempty) (ht' : T.Nonempty)
    (hc : ∀ x ∈ S, ∀ y ∈ T, ¬away H x y) :
    S.card + T.card + min S.card T.card ≤ 12*H := by
  obtain ⟨r,hr⟩ := hs'
  obtain ⟨t,ht₀⟩ := ht'
  have hh (y) (hy : y ∈ T) := close hw (hc r hr y hy)
  have h₁ : T.card ≤ (east H r T false).card + (east H r T true).card :=
    cover ht hh
  have h₂ : S.card ≤ (west H r S false).card + (west H r S true).card := by
    apply cover hs
    intro x hx
    obtain ⟨e,u,hu,hu',hl⟩ := hh t ht₀
    obtain ⟨d,v,hv,hv',hm⟩ := close (x:=t) (y:=x) hw (fun h => hc x hx t ht₀ (flip h))
    exact ⟨xor e d,u+v-8*H,by omega,by omega,combine hl hm hu hv⟩
  have h (e d : Bool) (hx : 0 < (west H r S e).card) (hy : 0 < (east H r T d).card) :=
    limits hc (card_pos.mp hx) (card_pos.mp hy)
  apply four (card_pos.mpr ⟨r,hr⟩) (card_pos.mpr ⟨t,ht₀⟩) h₂ h₁
  · simpa [radius,← mul_assoc] using h false false
  · simpa [radius,← mul_assoc] using h false true
  · simpa [radius,← mul_assoc] using h true false
  · simpa [radius,← mul_assoc] using h true true

/-! ### Reachable sets and the numerical recursion -/

variable {B : ℕ → Finset ℕ} {j : ℕ}

def live (H : ℕ) (X : Finset ℕ) := range (space H) \ X
def digit (H : ℕ) (X : Finset ℕ) := (live H X).image fun a => a%(32*H)

lemma small (hw : 2 ≤ H) (X : Finset ℕ) : digit H X ⊆ range (32*H) := by
  intro x hx
  obtain ⟨_,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ (by omega))

theorem digit_count (hw : 2 ≤ H) (X : Finset ℕ) :
    space H ≤ (digit H X).card*(4*H) + X.card := by
  have he : (live H X).card ≤ ((digit H X) ×ˢ range (4*H)).card := by
    apply card_le_card_of_injOn (fun z => (z%(32*H),z/(32*H)))
    · intro x hx
      refine mem_product.mpr ⟨mem_image_of_mem _ hx, mem_range.mpr ?_⟩
      have hl := mem_range.mp (mem_sdiff.mp hx).1
      rw [Nat.div_lt_iff_lt_mul (by omega),mul_comm]
      exact hl
    intro x _ y _ h
    have hl : x%(32*H)=y%(32*H) := congrArg Prod.fst h
    have hu : x/(32*H)=y/(32*H) := congrArg Prod.snd h
    exact (Nat.mod_add_div x _).symm.trans (by rw [hl,hu,Nat.mod_add_div])
  rw [card_product,card_range] at he
  have h : space H ≤ (live H X).card + X.card := by
    calc
      _ = (range (space H)).card := (card_range _).symm
      _ ≤ (live H X ∪ X).card := card_le_card fun i hi =>
        if h : i ∈ X then mem_union.mpr (Or.inr h) else mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hi,h⟩))
      _ ≤ _ := card_union_le _ _
  omega

def reach (H : ℕ) (B : ℕ → Finset ℕ) : ℕ → Finset ℕ
  | 0 => range (32*H)
  | j+1 => (digit H (B j)).filter fun y => ∃ x ∈ reach H B j, away H x y

lemma reach_sub (hw : 2 ≤ H) (B : ℕ → Finset ℕ) (j : ℕ) :
    reach H B j ⊆ range (32*H) := by
  cases j with
  | zero => exact Subset.rfl
  | succ j => exact (filter_subset _ _).trans (small hw _)

def loss (H s : ℕ) := if s = 0 then 32*H else
  if s ≤ 4*H then 12*H-2*s else (12*H-s)/2

lemma estimate (hw : 2 ≤ H) (B : ℕ → Finset ℕ) (j : ℕ) :
    (digit H (B j)).card ≤ (reach H B (j+1)).card + loss H (reach H B j).card := by
  let A := reach H B j
  let C := digit H (B j)
  let T := C \ reach H B (j+1)
  have hT : T ⊆ range (32*H) := sdiff_subset.trans (small hw _)
  have he : T.card + (reach H B (j+1)).card = C.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  change C.card ≤ _ + loss H A.card
  by_cases ha : A.card=0
  · have hh := card_le_card hT
    rw [card_range] at hh
    rw [loss,ite_eq_left ha]
    omega
  by_cases ht : T.card=0
  · omega
  have h := incompatible hw (reach_sub hw B j) hT
    (card_pos.mp (by exact Nat.pos_of_ne_zero ha)) (card_pos.mp (Nat.pos_of_ne_zero ht))
    (fun x hx y hy he => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,x,hx,he⟩))
  change A.card+T.card+min A.card T.card ≤ 12*H at h
  unfold loss
  split_ifs <;> omega

def left (H : ℕ) (B : ℕ → Finset ℕ) : ℕ → ℕ
  | 0 => 32*H
  | j+1 => (digit H (B j)).card - loss H (left H B j)

lemma monotone (hw : 2 ≤ H) (B : ℕ → Finset ℕ) (j : ℕ) :
    left H B j ≤ (reach H B j).card := by
  induction j with
  | zero => simp [left,reach]
  | succ j ih =>
    have he := estimate hw B j
    rw [left]
    have hh : loss H (reach H B j).card ≤ loss H (left H B j) := by
      unfold loss
      split_ifs <;> omega
    omega

lemma sustained (hw : 2 ≤ H) (ha : ∀ j, 8*H ≤ (digit H (B j)).card) (j : ℕ) :
    4*H ≤ left H B j := by
  induction j with
  | zero => simp [left];omega
  | succ j ih =>
    have := ha j
    rw [left]
    unfold loss
    split_ifs <;> omega

/-! ### Lifting compatible low digits -/

lemma next (hw : 2 ≤ H) {X : Finset ℕ} (hy : y ∈ digit H X)
    (hh : away H (x%(32*H)) y) :
    ∃ z, z%space H ∉ X ∧ z%(32*H) = y ∧ ∃ g t, Allowed H g ∧ z=x+g+32*H*t := by
  obtain ⟨g,hg,h⟩ := hh
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  obtain ⟨hu',hu⟩ := mem_sdiff.mp hu
  let z := u+space H*(x+g)
  have hz : z ≡ u [MOD space H] := by
    unfold z
    rw [Nat.add_modulus_mul_modEq_iff]
  have he : z%(32*H)=u%(32*H) := hz.of_dvd (dvd_mul_right _ _)
  have hc : x+g ≤ z := le_trans
    (Nat.le_mul_of_pos_left _ (show 0 < space H by unfold space; positivity)) (Nat.le_add_left _ _)
  have ht : z ≡ x+g [MOD 32*H] := by
    apply (show z ≡ u%(32*H) [MOD 32*H] from by rw [← he];exact (Nat.mod_modEq _ _).symm).trans
    exact h.trans ((Nat.mod_modEq _ _).add_right _)
  obtain ⟨t,hh⟩ := ht.symm.dvd'
  refine ⟨z,?_,he,g,t,hg,by omega⟩
  rw [show z%space H = u from (show z%space H=u%space H from hz).trans
    (Nat.mod_eq_of_lt (mem_range.mp hu'))]
  exact hu

lemma trail (hw : 2 ≤ H) (hx : x ∈ reach H B j) :
    ∃ w, Step H w ∧ w j%(32*H) = x ∧ ∀ k < j, w (k+1)%space H ∉ B k := by
  induction j generalizing x with
  | zero =>
    have hl : x < 32*H := mem_range.mp hx
    refine ⟨fun k => x+4*H*k,fun k => ?_,by simpa using Nat.mod_eq_of_lt hl,by simp⟩
    exact ⟨4*H,0,Or.inl ⟨le_rfl,by omega⟩,by ring⟩
  | succ j ih =>
    obtain ⟨hm,y,hy,he⟩ := mem_filter.mp hx
    obtain ⟨w,ha,hb,hc⟩ := ih hy
    obtain ⟨z,hu,hv,g,t,hg,hz⟩ := next (x:=w j) hw hm (hb.symm ▸ he)
    let W (i : ℕ) := if i ≤ j then w i else z+4*H*(i-(j+1))
    have hold (i : ℕ) (hi : i ≤ j) : W i = w i := by simp [W,hi]
    have hnew : W (j+1) = z := by simp [W]
    refine ⟨W,?_,?_,?_⟩
    · intro i
      rcases lt_trichotomy i j with h|h|h
      · rw [hold _ h,hold _ h.le]
        exact ha i
      · subst i
        rw [hnew,hold _ le_rfl]
        exact ⟨g,t,hg,hz⟩
      refine ⟨4*H,0,Or.inl ⟨le_rfl,by omega⟩,?_⟩
      simp only [W,ite_eq_right (by omega : ¬ i+1 ≤ j),ite_eq_right (by omega : ¬ i ≤ j)]
      rw [show i+1-(j+1)=i-(j+1)+1 by omega]
      ring
    · rwa [hnew]
    intro k hk
    rcases (show k < j ∨ k=j by omega) with h|rfl
    · rw [hold _ h]
      exact hc k h
    rwa [hnew]

open Filter


/-- Lifting an infinite compatible sequence of digit choices to actual translations. -/
theorem infinite (hw : 2 ≤ H) (ha : ∀ j, 0 < left H B j) :
    ∃ w, Step H w ∧ ∀ k, w k%space H ∉ B k := by
  have hs : 0 < space H := by unfold space; positivity
  have h (j : ℕ) : ∃ w, Step H w ∧ ∀ k < j, w (k+1)%space H ∉ B k := by
    obtain ⟨x,hx⟩ := card_pos.mp ((ha j).trans_le (monotone hw B j))
    obtain ⟨w,h₁,_,h₂⟩ := trail hw hx
    exact ⟨w,h₁,h₂⟩
  choose F hF using h
  let D := Ultrafilter.of (atTop : Filter ℕ)
  have sel (k : ℕ) : ∃ v ∈ range (space H), ∀ᶠ j in D, F j (k+1)%space H = v := by
    apply (Ultrafilter.eventually_exists_mem_iff (range (space H)).finite_toSet).mp
    exact Eventually.of_forall fun _ => ⟨_,mem_range.mpr (Nat.mod_lt _ hs),rfl⟩
  choose f hf using sel
  have good (k : ℕ) : f k ∉ B k := by
    have hh : ∀ᶠ j in D, k < j :=
      (eventually_gt_atTop k).filter_mono (Ultrafilter.of_le atTop)
    obtain ⟨j,hj,he⟩ := (hh.and (hf k).2).exists
    rw [← he]
    exact (hF j).2 k hj
  have moves (k : ℕ) : away H (f k) (f (k+1)%(32*H)) := by
    obtain ⟨j,hx,hy⟩ := ((hf k).2.and (hf (k+1)).2).exists
    obtain ⟨g,t,hg,he⟩ := (hF j).1 (k+1)
    refine ⟨g,hg,?_⟩
    rw [← hx,← hy,he]
    apply (Nat.mod_modEq _ _).trans
    apply ((Nat.mod_modEq _ _).of_dvd (dvd_mul_right _ _)).trans
    rw [Nat.add_modulus_mul_modEq_iff]
    exact (((Nat.mod_modEq _ _).of_dvd (dvd_mul_right _ _)).symm.add_right _)
  let State (j : ℕ) := {x // x%space H=f j}
  have can (j : ℕ) (x : State j) :
      ∃ y : State (j+1), ∃ g t, Allowed H g ∧ y.val=x.val+g+32*H*t := by
    have hd : f (j+1)%(32*H) ∈ digit H (range (space H) \ {f (j+1)}) :=
      mem_image.mpr ⟨f (j+1),mem_sdiff.mpr ⟨(hf _).1,
        fun h => (mem_sdiff.mp h).2 (mem_singleton_self _)⟩,rfl⟩
    have he : x.val%(32*H) ≡ f j [MOD 32*H] :=
      (Nat.mod_modEq _ _).trans ((show x.val ≡ f j [MOD space H] from
        x.property.trans (Nat.mod_eq_of_lt (mem_range.mp (hf j).1)).symm).of_dvd (dvd_mul_right _ _))
    obtain ⟨g,hg,hh⟩ := moves j
    obtain ⟨z,hz,_,hr⟩ := next (x:=x.val) hw hd ⟨g,hg,hh.trans (he.symm.add_right _)⟩
    have hv : z%space H=f (j+1) := by
      by_contra hn
      exact hz (mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ hs),fun h => hn (mem_singleton.mp h)⟩)
    exact ⟨⟨z,hv⟩,hr⟩
  let init : State 0 := ⟨f 0,Nat.mod_eq_of_lt (mem_range.mp (hf 0).1)⟩
  let w : ∀ j, State j := Nat.rec init (fun j x => (can j x).choose)
  exact ⟨fun j => (w j).val,fun j => (can j (w j)).choose_spec,
    fun j => by rw [(w j).property];exact good _⟩

lemma eight (hw : 2 ≤ H) {X : Finset ℕ} (hx : X.card < H*(96*H+4)) :
    8*H ≤ (digit H X).card := by
  by_contra! hn
  have h := digit_count hw X
  have hq := Nat.mul_le_mul_right (4*H) (show (digit H X).card+1 ≤ 8*H by omega)
  unfold space at h
  nlinarith only [h,hq,hx]

theorem coordinated (hw : 2 ≤ H) (h : ∀ j, (B j).card < H*(96*H+4)) :
    ∃ w, Step H w ∧ ∀ k, w k%space H ∉ B k :=
  infinite hw fun j => (show 0 < 4*H by omega).trans_le
    (sustained hw (fun k => eight hw (h k)) j)

end SlidingSidon.Profile
