module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

/-! Finite algebraic estimates for the exceptional-frequency count.
    All subspaces are over the rationals, also for composite moduli. -/

@[expose] public section

open Finset Module
open scoped Classical
noncomputable section
namespace FreimanLists

variable {k t s : ℕ}
abbrev ZVec (t : ℕ) := Fin t → ℤ
abbrev QVec (t : ℕ) := Fin t → ℚ
abbrev CVec (t k : ℕ) := Fin t → ZMod k

def liftQ : ZVec t →ₗ[ℤ] QVec t where
  toFun x i := x i
  map_add' x y := by ext; simp
  map_smul' n x := by ext; simp

def reduce (k : ℕ) : ZVec t →ₗ[ℤ] CVec t k where
  toFun x i := x i
  map_add' x y := by ext; simp
  map_smul' n x := by ext; simp

/-- Integer vectors lying in a rational subspace. -/
def integral (V : Submodule ℚ (QVec t)) : Submodule ℤ (ZVec t) :=
  (V.restrictScalars ℤ).comap liftQ

lemma integral_rank (V : Submodule ℚ (QVec t)) :
    finrank ℤ (integral V) ≤ finrank ℚ V := by
  let K := integral V
  let f : K →ₗ[ℤ] V :=
    { toFun := fun x => ⟨liftQ x.val, x.property⟩
      map_add' := fun x y => Subtype.ext (map_add liftQ x.val y.val)
      map_smul' := fun n x => Subtype.ext (map_smul liftQ n x.val) }
  have fi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    ext i
    have hh := congrFun (congrArg Subtype.val h) i
    exact Int.cast_injective (α := ℚ) hh
  have hi := (finBasis ℤ K).linearIndependent.map' f (LinearMap.ker_eq_bot.mpr fi)
  have hq := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hi
  simpa using hq.fintype_card_le_finrank

variable [NeZero k]

def residues (k : ℕ) [NeZero k] (V : Submodule ℚ (QVec t)) : Finset (CVec t k) :=
  univ.filter fun u => ∃ x : ZVec t, liftQ x ∈ V ∧ reduce k x = u

lemma residues_card (V : Submodule ℚ (QVec t)) (hV : finrank ℚ V ≤ s) :
    (residues k V).card ≤ k^s := by
  let K := integral V
  let r := finrank ℤ K
  let b := finBasis ℤ K
  let g := (reduce k).comp K.subtype
  let e (a : Fin r → ZMod k) : CVec t k := ∑ i, a i • g (b i)
  have hsub : residues k V ⊆ univ.image e := by
    intro u hu
    obtain ⟨_, x, hx, rfl⟩ := mem_filter.mp hu
    let y : K := ⟨x,hx⟩
    refine mem_image.mpr ⟨(fun i => ((b.repr y i : ℤ) : ZMod k)), mem_univ _, ?_⟩
    change e _ = g y
    have h := congrArg g (b.sum_repr y)
    rw [map_sum] at h
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h
    rw [map_smul]
    ext j
    simp
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne _))
    ((integral_rank V).trans hV)

lemma telescope (w z : ZMod k → ZVec t)
    (h : ∀ a, k • z a = w a + w 1 - w (a + 1)) :
    ∑ a, z a = w 1 := by
  have perm : ∑ a, w (a + 1) = ∑ a, w a :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod k)) _ _ (fun a => rfl)
  apply (nsmul_right_inj (M := ZVec t) (NeZero.ne k)).mp
  simp_rw [smul_sum, h, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    ZMod.card, perm]
  abel

/-- A list of s small vectors specifies the rational span. -/
def encoded {A : Finset (QVec t)} (F : Fin s → ↥A) : Submodule ℚ (QVec t) :=
  Submodule.span ℚ (Set.range fun i => (F i).val)

lemma encode (A : Finset (QVec t)) (zero : 0 ∈ A)
    (V : Submodule ℚ (QVec t)) (hV : finrank ℚ V ≤ s)
    (z : ZMod k → QVec t) (hz : ∀ a, z a ∈ A ∧ z a ∈ V) :
    ∃ F : Fin s → ↥A, ∀ a, z a ∈ encoded F := by
  obtain ⟨S, hS, _, hspan, hlin⟩ :=
    exists_linearIndepOn_id_extension
      (K := ℚ) (s := ∅) (linearIndependent_empty ℚ (QVec t))
      (Set.empty_subset (Set.range z))
  let _ := ((Set.finite_range z).subset hS).fintype
  have hsub : S ⊆ (V : Set (QVec t)) := by
    intro y hy
    obtain ⟨i, rfl⟩ := hS hy
    exact (hz i).2
  have hs : Fintype.card S ≤ Fintype.card (Fin s) := by
    rw [Fintype.card_fin, ← Set.toFinset_card, ← finrank_span_set_eq_card hlin]
    exact (Submodule.finrank_mono (Submodule.span_le.mpr hsub)).trans hV
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
  have incl : ∀ x : S, x.val ∈ A := by
    intro x
    obtain ⟨a, h⟩ := hS x.property
    exact h ▸ (hz a).1
  let g (x : S) : ↥A := ⟨x.val, incl x⟩
  let F := Function.extend e g (fun _ => ⟨0, zero⟩)
  refine ⟨F, fun a => ?_⟩
  have h : S ⊆ Set.range (fun i => (F i).val) := by
    intro x hx
    exact ⟨e ⟨x,hx⟩, congrArg Subtype.val
      (e.injective.extend_apply g (fun _ => ⟨0,zero⟩) ⟨x,hx⟩)⟩
  exact Submodule.span_mono h (hspan (Set.mem_range_self a))

/-- Finite algebraic form of the counting step in Lemma 4.
    The defect equations are needed only for translation by one. -/
theorem exceptional_bound (A : Finset (QVec t)) (zero : 0 ∈ A)
    (U : Finset (CVec t k))
    (h : ∀ u ∈ U, ∃ (V : Submodule ℚ (QVec t)) (w z : ZMod k → ZVec t),
      finrank ℚ V ≤ s ∧ reduce k (w 1) = u ∧
      ∀ a, k • z a = w a + w 1 - w (a + 1) ∧
        liftQ (z a) ∈ A ∧ liftQ (z a) ∈ V) :
    U.card ≤ A.card^s * k^s := by
  let B (F : Fin s → ↥A) := residues k (encoded F)
  have hU : U ⊆ univ.biUnion B := by
    intro u hu
    obtain ⟨V,w,z,hV,hw,hz⟩ := h u hu
    obtain ⟨F,hF⟩ := encode A zero V hV (fun a => liftQ (z a)) (fun a => (hz a).2)
    refine mem_biUnion.mpr ⟨F, mem_univ _, mem_filter.mpr ⟨mem_univ _, w 1, ?_, hw⟩⟩
    rw [← telescope w z (fun a => (hz a).1), map_sum]
    exact (encoded F).sum_mem fun a _ => hF a
  have hB (F : Fin s → ↥A) : (B F).card ≤ k^s := by
    apply residues_card
    exact (finrank_range_le_card (R := ℚ) (fun i => (F i).val)).trans_eq (Fintype.card_fin _)
  refine (card_le_card hU).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ : Fin s → ↥A, k^s := sum_le_sum fun F _ => hB F
    _ = _ := by simp

end FreimanLists
