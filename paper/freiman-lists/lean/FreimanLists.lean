module

public import SidonSubsets
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

/-! List selection by a Hall bound and finite algebraic estimates for the exceptional-frequency count.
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

/-- Finite bounded-defect count in Section 11.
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


/-! A single projection and a Hall condition for freely assigned labels. -/

section Lists

omit [NeZero k]

open SidonSubsets

/-- The squared deficit in total mass plus the sum of squared cell counts. -/
def cost (J : Finset ℕ) (m : ℤ) (L : ℕ → ℤ) : ℤ :=
  (m - ∑ b ∈ J, L b)^2 + ∑ b ∈ J, L b ^ 2

def active (J : Finset ℕ) (L : ℕ → ℤ) : Finset ℕ := J.filter (fun b => L b ≠ 0)

lemma cost_nonneg (J : Finset ℕ) (m : ℤ) (L : ℕ → ℤ) : 0 ≤ cost J m L :=
  add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma row_cost (J : Finset ℕ) (m : ℤ) (L : ℕ → ℤ) :
    m^2 ≤ ((active J L).card + 1 : ℤ) * cost J m L := by
  let S := active J L
  let f : Option ↥S → ℤ := fun i => i.elim (m - ∑ b ∈ S, L b) (fun b => L b.val)
  have hs : ∑ b ∈ S, L b = ∑ b ∈ J, L b := by
    exact sum_subset (filter_subset _ _) fun b hb hn => by
      by_contra h
      exact hn (mem_filter.mpr ⟨hb,h⟩)
  have ht : ∑ b ∈ S, L b^2 = ∑ b ∈ J, L b^2 := by
    refine sum_subset (filter_subset _ _) fun b hb hn => ?_
    have hh : L b = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hb,h⟩)
    simp [hh]
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  rw [Fintype.sum_option, Fintype.sum_option,card_univ,Fintype.card_option,Fintype.card_coe] at h
  simp only [f, Option.elim, Finset.univ_eq_attach, sum_attach, sub_add_cancel,
    Nat.cast_add, Nat.cast_one] at h
  rw [hs,sum_attach S (fun b => L b^2),ht] at h
  exact h

/-- If the total potential is small, distinct active labels exist. -/
theorem choose_active {J : Finset ℕ} {m : ℤ} {L : Fin k → ℕ → ℤ}
    (h : ∑ i, cost J m (L i) < m^2) :
    ∃ b : Fin k → ℕ, Function.Injective b ∧ ∀ i, b i ∈ active J (L i) := by
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro S
  by_contra! hs
  have hp : 0 < (S.card : ℤ) := by exact_mod_cast Nat.zero_lt_of_lt hs
  have hh (i) (hi : i ∈ S) : m^2 ≤ (S.card : ℤ) * cost J m (L i) := by
    have hi' : active J (L i) ⊆ S.biUnion (fun j => active J (L j)) :=
      fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩
    have hi'' := (card_le_card hi').trans_lt hs
    exact (row_cost J m (L i)).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.add_one_le_of_lt hi'') (cost_nonneg _ _ _))
  have sum := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,← mul_sum] at sum
  have hsub := sum_le_sum_of_subset_of_nonneg (f := fun i => cost J m (L i))
    (subset_univ S) (fun _ _ _ => cost_nonneg _ _ _)
  exact (not_le.mpr ((mul_lt_mul_of_pos_left (hsub.trans_lt h) hp))) sum

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {n w : ℕ} {J : Finset ℕ} {B : ℕ → Finset F}

omit [Fintype F] in
lemma combine_cells (P : Finset F) (h : (J : Set ℕ).PairwiseDisjoint B) (r : F × F) :
    ∑ b ∈ J, total P (B b) r = total P (J.biUnion B) r := by
  unfold total
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let g (z : F) := if affine r x = z then 1 else 0
  have eq (C : Finset F) : hit C x r = ∑ z ∈ C, g z := by simp [hit,g]
  simp_rw [eq, sum_biUnion h]


def counts (P : Finset F) (B : ℕ → Finset F) (r : F × F) (b : ℕ) : ℤ :=
  (Fintype.card F : ℤ) * (total P (B b) r : ℤ)

/-- Both terms of the potential use only the first two moments of affine maps. -/
lemma mean_cost {P : Finset F}
    (hP : P.card = n) (hn : 0 < n) (hd : (J : Set ℕ).PairwiseDisjoint B)
    (hb : ∀ b ∈ J, (B b).card = w) :
    let q : ℤ := Fintype.card F
    let m := (n : ℤ) * J.card * w
    ∑ r, cost J m (counts P B r) ≤ q^2 * m * (2*q+n*w) := by
  intro q m
  let C := J.biUnion B
  have hc : C.card = J.card * w := by
    rw [show C = _ from rfl, card_biUnion hd, sum_eq_card_nsmul hb,smul_eq_mul]
  have ht (D : Finset F) :
      ∑ r, (total P D r : ℤ) = (n : ℤ) * (q * D.card) := by
    rw [← Nat.cast_sum, total_mass, hP]
    simp [q]
  have hs (D : Finset F) :
      ∑ r, (total P D r : ℤ)^2 =
      (n : ℤ) * (((n : ℤ)-1)*D.card^2+q*D.card) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) (total_square P D)
    rw [hP] at h
    push_cast [Nat.cast_sub hn] at h
    exact h
  have h1 (r : F × F) : ∑ b ∈ J, counts P B r b = q * (total P C r : ℤ) := by
    unfold counts
    rw [← mul_sum,← Nat.cast_sum,combine_cells P hd]
  have h2 (b) (h : b ∈ J) :
      ∑ r, counts P B r b^2 =
      q^2 * ((n : ℤ)*(((n : ℤ)-1)*w^2+q*w)) := by
    unfold counts
    simp_rw [mul_pow, ← mul_sum, hs, hb b h]
    rfl
  have h3 (r : F × F) :
      (m - q * (total P C r : ℤ))^2 =
      m^2 - (2*m*q) * (total P C r : ℤ) + q^2 * (total P C r : ℤ)^2 := by ring
  unfold cost
  simp_rw [h1,h3]
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul, ← mul_sum,
    ← mul_sum, ht, hs, hc, Nat.cast_mul, sum_comm, sum_eq_card_nsmul h2, nsmul_eq_mul]
  dsimp [m,q]
  nlinarith only [show 0 ≤ (Fintype.card F : ℤ)^2 * n * J.card * (J.card+1 : ℤ) * w^2 by positivity]


theorem choose_cells (P : Fin k → Finset F)
    (hP : ∀ i, (P i).card = n) (hd : (J : Set ℕ).PairwiseDisjoint B)
    (hb : ∀ b ∈ J, (B b).card = w)
    (hsize : k*(2*Fintype.card F+n*w) < n*J.card*w) :
    ∃ (r : F × F) (b : Fin k → ℕ), Function.Injective b ∧
      ∀ i, b i ∈ J ∧ total (P i) (B (b i)) r ≠ 0 := by
  let q : ℤ := Fintype.card F
  let m := (n : ℤ) * J.card * w
  have hs : (k : ℤ) * (2*q+n*w) < m := by
    dsimp [q,m]
    exact_mod_cast hsize
  have hm : 0 < m := lt_of_le_of_lt (by dsimp [q]; positivity) hs
  have hq : 0 < q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α := F))
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hsize)
  have hu : ∑ r, ∑ i, cost J m (counts (P i) B r) < q^2 * m^2 := by
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_sum fun i _ => mean_cost (hP i) hn hd hb)
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    nlinarith only [mul_lt_mul_of_pos_left hs (show 0 < q^2*m by positivity)]
  have hw : ∃ r, ∑ i, cost J m (counts (P i) B r) < m^2 := by
    by_contra! hf
    have h := sum_le_sum (s := univ) (fun r _ => hf r)
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul] at h
    exact hu.not_ge (by simpa only [q,sq] using h)
  obtain ⟨r,hr⟩ := hw
  obtain ⟨b,hb',hactive⟩ := choose_active (L := fun i => counts (P i) B r) hr
  refine ⟨r,b,hb',fun i => ?_⟩
  obtain ⟨hi, ht⟩ := mem_filter.mp (hactive i)
  exact ⟨hi,fun he => ht (by simp [counts,he])⟩


/-- An arbitrary prescribed collection of labels, each used at most once. -/
theorem free_labels {m : ℕ} (hm : 0 < m) (hj : J ⊆ range m)
    (A : Fin k → Finset ℕ) (hA : ∀ i, (A i).card = n)
    (hsize : k*(4*m+n) < n*J.card) :
    ∃ (x b : Fin k → ℕ), Function.Injective b ∧
      (∀ i, x i ∈ A i ∧ b i ∈ J) ∧
      ∀ i j u v, x i + x j = x u + x v → b i+b j ≡ b u+b v [MOD m] := by
  let U := univ.biUnion A
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes
    (U.sup id + 1 + 2*m*(4*k*m+1))
  let _ : Fact q.Prime := ⟨hprime⟩
  let w := q / (2*m)
  have hd : 0 < 2*m := by omega
  have hw : 4*k*m+1 ≤ w := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
  have hl : 2*m*w ≤ q := Nat.mul_div_le q (2*m)
  have hu : q < 2*m*w+2*m := by
    have := Nat.mod_add_div q (2*m)
    have := Nat.mod_lt q hd
    unfold w
    omega
  have hs (x) (hx : x ∈ U) : x < q := by
    have hx' : x ≤ U.sup id := le_sup (f:=id) hx
    omega
  let P (i : Fin k) := (A i).image (fun x : ℕ => (x : ZMod q))
  have hc (i) : (P i).card = n := by
    rw [← hA i]
    exact card_image_iff.mpr fun x hx y hy => small_cast
      (hs x (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))
      (hs y (mem_biUnion.mpr ⟨i,mem_univ _,hy⟩))
  have hD : (J : Set ℕ).PairwiseDisjoint (cell q m w) := by
    intro i hi j hj' hij
    exact disjoint_left.mpr fun _ h1 h2 => hij
      ((decode_cell hl (mem_range.mp (hj hi)) h1).2.symm.trans
        (decode_cell hl (mem_range.mp (hj hj')) h2).2)
  have hbound : k*(2*Fintype.card (ZMod q)+n*w) < n*J.card*w := by
    rw [ZMod.card]
    nlinarith only [hw, Nat.mul_le_mul_right w (Nat.add_one_le_of_lt hsize),
      Nat.mul_le_mul_left (2*k) hu.le]
  obtain ⟨r,b,hi,hb⟩ := choose_cells P hc hD
    (fun _ h => cell_size hl (mem_range.mp (hj h))) hbound
  have pick (i : Fin k) : ∃ x ∈ A i, affine r x ∈ cell q m w (b i) := by
    have he : ∃ z ∈ P i, affine r z ∈ cell q m w (b i) := by
      by_contra! hf
      exact (hb i).2 (sum_eq_zero fun z hz => ite_eq_right (hf z hz))
    obtain ⟨z,hz,he⟩ := he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨x,hx,he⟩
  choose x hx hv using pick
  refine ⟨x,b,hi,fun i => ⟨hx i,(hb i).1⟩,fun i j u v e => ?_⟩
  let _ : Nonempty (Fin k) := ⟨i⟩
  let g (a : ℕ) := x (Function.invFun b a)
  have hg (a) : g (b a) = x a := congrArg x (Function.leftInverse_invFun hi a)
  let I := univ.image b
  have hI (a) : b a ∈ I := mem_image_of_mem _ (mem_univ _)
  have hI' : I ⊆ range m := by
    intro l h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact hj (hb a).1
  have ha (a) (h : a ∈ I) : affine r (g a) ∈ cell q m w a := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact (hg a).symm ▸ hv a
  exact lift_sums (f := g) r hl hI' ha _ (hI i) _ (hI j) _ (hI u) _ (hI v)
    (by simpa only [hg] using e)


/-- Independent lists of integers admit Sidon representatives
    whenever the finite prime inequality holds. -/
theorem sidon_lists {p : ℕ} (hp : Nat.Prime p)
    (A : Fin k → Finset ℤ) (hA : ∀ i, n ≤ (A i).card)
    (hsize : k*(4*(p*(p-1))+n) < n*(p-1)) :
    ∃ x : Fin k → ℤ, (∀ i, x i ∈ A i) ∧ ∀ i j u v, x i + x j = x u + x v →
      (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  choose S hS hcard using (fun i => exists_subset_card_eq (hA i))
  let c : ℤ := ↑((univ.biUnion S).sup Int.natAbs)
  let g (y : ℤ) := (y+c).toNat
  have hg (i : Fin k) (y) (hy : y ∈ S i) : (g y : ℤ) = y+c := by
    have hl : y.natAbs ≤ (univ.biUnion S).sup Int.natAbs :=
      le_sup (f := Int.natAbs) (mem_biUnion.mpr ⟨i,mem_univ _,hy⟩)
    unfold g c
    omega
  let P (i) := (S i).image g
  have hc (i) : (P i).card = n := by
    rw [← hcard i]
    exact card_image_iff.mpr fun a ha b hb e => by
      have he := congrArg (fun z : ℕ => (z : ℤ)) e
      rw [hg i a ha, hg i b hb] at he
      exact add_right_cancel he
  obtain ⟨J,hj,hv,hs⟩ := ruzsa p hp
  obtain ⟨x,b,hi,hb,he⟩ := free_labels
    (Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)) hj P hc (by rwa [hv])
  let f (i) : ℤ := (x i : ℤ)-c
  have hf (i) : f i ∈ A i := by
    obtain ⟨y,hy,h⟩ := mem_image.mp (hb i).1
    unfold f
    rw [← h,hg i y hy,add_sub_cancel_right]
    exact hS i hy
  have first (i j u v) (e : f i + f j = f u + f v) : i = u ∨ i = v := by
    apply Or.imp (@hi i u) (@hi i v)
    apply hs _ (hb i).2 _ (hb j).2 _ (hb u).2 _ (hb v).2
    apply he
    unfold f at e
    omega
  refine ⟨f,hf,fun i j u v e => ?_⟩
  have eq (a b) (h : f a = f b) : a = b :=
    (first a a b b (by rw [h])).elim id id
  rcases first i j u v e with rfl | rfl
  · exact Or.inl ⟨rfl, eq _ _ (add_left_cancel e)⟩
  · exact Or.inr ⟨rfl, eq _ _ (add_left_cancel (e.trans (add_comm _ _)))⟩

end Lists

end FreimanLists
