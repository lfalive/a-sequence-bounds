module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Finite estimates for the trace of a prime-indexed Hankel matrix.
The sieve comparison works on every downward-closed family of subsets.
The matrix decomposition works for every symmetric real array.
The four-label inequality is independent of interval and prime counting. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace PrimeHankel

section Sieve
variable {ι : Type} [DecidableEq ι]

/-- A multiplicative sum with a downward-closed support restriction. -/
def cutoff (P : Finset ι) (ok : Finset ι → Prop) (g : ι → ℝ) : ℝ :=
  ∑ t ∈ P.powerset, if ok t then ∏ i ∈ t, g i else 0

private lemma cutoff_insert (P : Finset ι) (ok : Finset ι → Prop)
    (g : ι → ℝ) (p : ι) (hp : p ∉ P) :
    cutoff (insert p P) ok g =
      cutoff P ok g + g p * cutoff P (fun t => ok (insert p t)) g := by
  have h0 (t : Finset ι) (ht : t ∈ P.powerset) : p ∉ t :=
    notMem_of_mem_powerset_of_notMem ht hp
  have hd : Disjoint P.powerset (P.powerset.image (insert p)) := by
    apply disjoint_left.mpr
    intro t ht hi
    obtain ⟨s, _, rfl⟩ := mem_image.mp hi
    exact h0 _ ht (mem_insert_self _ _)
  have hi : Set.InjOn (insert p) (P.powerset : Set (Finset ι)) := by
    intro t ht u hu he
    simpa only [erase_insert (h0 t ht),erase_insert (h0 u hu)]
      using congrArg (fun s : Finset ι => s.erase p) he
  unfold cutoff
  rw [powerset_insert,sum_union hd,sum_image hi,mul_sum]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro t ht
  rw [prod_insert (h0 t ht),mul_ite,mul_zero]

/-- For a cutoff, replacing one Euler factor costs at most the larger of
one and its ratio on the unrestricted product. -/
theorem cutoff_compare (P : Finset ι) (ok : Finset ι → Prop)
    (hdown : ∀ s t, s ⊆ t → ok t → ok s) (a b c : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 1 ≤ c i)
    (hr : ∀ i, 1 + b i ≤ c i * (1 + a i)) :
    cutoff P ok b ≤ (∏ i ∈ P, c i) * cutoff P ok a := by
  induction P using Finset.induction generalizing ok with
  | empty => simp [cutoff]
  | insert p P hp ih =>
    let sub := fun t => ok (insert p t)
    have hd : ∀ s t, s ⊆ t → sub t → sub s :=
      fun _ _ h => hdown _ _ (insert_subset_insert p h)
    have hz : 0 ≤ cutoff P sub a := by
      apply sum_nonneg
      intro t _
      split
      · exact prod_nonneg fun i _ => ha i
      · exact le_rfl
    have hs : cutoff P sub a ≤ cutoff P ok a := by
      apply sum_le_sum
      intro t _
      split
      · rename_i ht
        rw [ite_eq_left (hdown t (insert p t) (subset_insert _ _) ht)]
      split
      · exact prod_nonneg fun i _ => ha i
      · exact le_rfl
    let K := ∏ i ∈ P, c i
    have hK : 0 ≤ K := prod_nonneg fun i _ => zero_le_one.trans (hc i)
    rw [cutoff_insert P ok b p hp,cutoff_insert P ok a p hp,prod_insert hp]
    apply (add_le_add (ih ok hdown) (mul_le_mul_of_nonneg_left (ih sub hd) (hb p))).trans
    have aux : cutoff P ok a + b p * cutoff P sub a ≤
        c p * (cutoff P ok a + a p * cutoff P sub a) := by
      linarith only [mul_le_mul_of_nonneg_right (hr p) hz,
        mul_nonneg (sub_nonneg.mpr (hc p)) (sub_nonneg.mpr hs)]
    change K * _ + b p * (K * cutoff P sub a) ≤ c p * K * (_ + _ * cutoff P sub a)
    linarith only [mul_le_mul_of_nonneg_left aux hK]

end Sieve

section Trace

variable {ι : Type} [DecidableEq ι] (P : Finset ι) (A : ι → ι → ℝ)

def mass := ∑ p ∈ P, ∑ q ∈ P, A p q ^ 2
def diagonal := ∑ p ∈ P, ∑ q ∈ P, A p q ^ 4
def gram := ∑ p ∈ P, ∑ r ∈ P, (∑ q ∈ P, A p q * A r q)^2

def cross (p r : ι) :=
  ∑ q ∈ P, ∑ t ∈ P, if q = t then 0 else A p q * A r q * (A p t * A r t)

def oneRepeat := ∑ p ∈ P, cross P A p p
def distinct := ∑ p ∈ P, ∑ r ∈ P, if p = r then 0 else cross P A p r

private def equalCol (p r : ι) := ∑ q ∈ P, A p q ^ 2 * A r q ^ 2
private def rows := ∑ p ∈ P, (∑ q ∈ P, A p q ^ 2)^2

private lemma split_col (p r : ι) :
    (∑ q ∈ P, A p q * A r q)^2 = equalCol P A p r + cross P A p r := by
  unfold equalCol cross
  rw [sq,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hq' : A p q ^ 2 * A r q ^ 2 =
      ∑ t ∈ P, if q = t then A p q ^ 2 * A r q ^ 2 else 0 := by simp [hq]
  rw [mul_sum,hq',← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases ht : q = t
  · subst t
    simp only [ite_true]
    ring
  simp only [ite_eq_right ht,zero_add]

private lemma rows_split : rows P A = diagonal P A + oneRepeat P A := by
  unfold rows diagonal oneRepeat
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  simpa only [equalCol,← sq,show ∀ y:ℝ, (y^2)^2=y^4 by intro y; ring] using split_col P A p p

omit [DecidableEq ι] in
private lemma column_sum (hs : ∀ p r, A p r = A r p) :
    (∑ p ∈ P, ∑ r ∈ P, equalCol P A p r) = rows P A := by
  unfold equalCol rows
  have he (p) :
      (∑ r ∈ P, ∑ q ∈ P, A p q ^ 2 * A r q ^ 2) =
       ∑ q ∈ P, ∑ r ∈ P, A p q ^ 2 * A r q ^ 2 := sum_comm
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sq,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  rw [hs p q,hs r q]

/-- Three contributions to the fourth trace of a real symmetric array.
In the last term the row indices differ and the column indices differ. -/
theorem trace_split (hs : ∀ p r, A p r = A r p) :
    gram P A = diagonal P A + 2 * oneRepeat P A + distinct P A := by
  have h (p) (hp : p ∈ P) :
      (∑ r ∈ P, cross P A p r) = cross P A p p +
        ∑ r ∈ P, if p = r then 0 else cross P A p r := by
    have hh : cross P A p p = ∑ r ∈ P, if p = r then cross P A p p else 0 := by simp [hp]
    rw [hh,← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    by_cases hr : p = r
    · subst r
      simp
    simp [hr]
  unfold gram
  simp_rw [split_col,sum_add_distrib]
  rw [column_sum P A hs,sum_congr rfl h,sum_add_distrib,rows_split]
  unfold distinct oneRepeat
  ring

omit [DecidableEq ι] in
theorem diagonal_lower : diagonal P A ≤ gram P A := by
  unfold diagonal gram
  apply sum_le_sum
  intro p hp
  apply le_trans _ (single_le_sum (fun r _ => sq_nonneg (∑ q ∈ P, A p q * A r q)) hp)
  have h := sum_sq_le_sq_sum_of_nonneg (s:=P) (f:=fun q => A p q ^ 2)
    (fun _ _ => sq_nonneg _)
  simpa only [← sq,show ∀ y:ℝ, (y^2)^2=y^4 by intro y; ring] using h

theorem trace_upper (hs : ∀ p r, A p r = A r p) {W : ℝ}
    (hw : ∀ p ∈ P, (∑ q ∈ P, A p q ^ 2) ≤ W) :
    gram P A ≤ 2*W*mass P A + distinct P A := by
  have hu : rows P A ≤ W * mass P A := by
    unfold rows mass
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hw p hp) (sum_nonneg fun _ _ => sq_nonneg _)
  have hd : 0 ≤ diagonal P A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  linarith only [hu,hd,trace_split P A hs,rows_split P A]

end Trace

section Weights

/-- A polynomial version of the six-term arithmetic-geometric mean bound. -/
lemma six_term (a b c d x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    6*y^2*x*(a*b*c*d) ≤ 2*x^3 + y^3 *
      (a^2*b^2*c^2 + a^2*b^2*d^2 + a^2*c^2*d^2 + b^2*c^2*d^2) := by
  let P := y^2*(a*b*c*d)
  let S := y^3 * (a^2*b^2*c^2 + a^2*b^2*d^2 + a^2*c^2*d^2 + b^2*c^2*d^2)
  have hp : 0 ≤ P := by unfold P; positivity
  have hs : 0 ≤ S := by unfold S; positivity
  have h0 : 2*y^3*(a*b*c*d)*(a*b+c*d) ≤ S := by
    unfold S
    linarith only [mul_nonneg (show 0 ≤ y^3 * (a*b)^2 by positivity) (sq_nonneg (c-d)),
      mul_nonneg (show 0 ≤ y^3 * (c*d)^2 by positivity) (sq_nonneg (a-b))]
  have h1 : 16*P^3 ≤ S^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) h0 2)
    unfold P
    linarith only [mul_nonneg (show 0 ≤ y^6 * (a*b*c*d)^2 by positivity)
      (sq_nonneg (a*b-c*d))]
  have h2 : 6*P*x - 2*x^3 ≤ S := by
    by_cases h : x^2 ≤ 4*P
    · by_contra! hn
      have hh := pow_lt_pow_left₀ hn hs (by decide : (2:ℕ) ≠ 0)
      linarith only [h1,hh,mul_nonneg (sq_nonneg (P-x^2)) (sub_nonneg.mpr h)]
    have h' : 3*P ≤ x^2 := by linarith
    linarith only [hs,mul_le_mul_of_nonneg_right h' hx]
  unfold P S at h2
  linarith only [h2]

variable {ξ : Type}

lemma triple (E : Finset ℕ) (U : Finset ξ) (a b c : ξ → ℕ) (f : ℕ → ℝ)
    (ha : ∀ t ∈ U, a t ∈ E) (hb : ∀ t ∈ U, b t ∈ E) (hc : ∀ t ∈ U, c t ∈ E)
    (hi : ∀ t ∈ U, ∀ u ∈ U, a t = a u → b t = b u → c t = c u → t = u) :
    (∑ t ∈ U, f (a t)^2 * f (b t)^2 * f (c t)^2) ≤ (∑ i ∈ E, f i ^ 2)^3 := by
  let φ := fun t => (a t,b t,c t)
  let F := fun v : ℕ × ℕ × ℕ => f v.1^2 * f v.2.1^2 * f v.2.2^2
  have hφ : Set.InjOn φ (U : Set ξ) := by
    intro t ht u hu he
    simp only [φ,Prod.mk.injEq] at he
    exact hi t ht u hu he.1 he.2.1 he.2.2
  have he : U.image φ ⊆ E ×ˢ E ×ˢ E := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨ha t ht,mem_product.mpr ⟨hb t ht,hc t ht⟩⟩
  have hh : (∑ v ∈ U.image φ, F v) ≤ ∑ v ∈ E ×ˢ E ×ˢ E, F v :=
    sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by unfold F; positivity)
  rw [sum_image hφ] at hh
  apply hh.trans
  unfold F
  simp_rw [sum_product,← mul_sum,← sum_mul]
  simp_rw [← mul_sum,← sum_mul]
  apply le_of_eq
  ring

/-- A cubic moment of the coefficients controls all fourth trace weights.
The labels are injective as quadruples and every three determine the fourth. -/
theorem four_labels (E : Finset ℕ) (U : Finset ξ) (a b c d : ξ → ℕ)
    (ha : ∀ t ∈ U, a t ∈ E) (hb : ∀ t ∈ U, b t ∈ E)
    (hc : ∀ t ∈ U, c t ∈ E) (hd : ∀ t ∈ U, d t ∈ E)
    (he : ∀ t ∈ U, a t + d t = b t + c t)
    (hi : ∀ t ∈ U, ∀ u ∈ U, a t = a u → b t = b u → c t = c u → d t = d u → t = u)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (g : ξ → ℝ) (hg : ∀ t ∈ U, 0 ≤ g t)
    {L : ℝ} (hL : 0 < L) (hw : 0 < ∑ i ∈ E, f i^2) (h3 : ∑ t ∈ U, g t^3 ≤ L^3) :
    (∑ t ∈ U, g t * (f (a t) * f (b t) * f (c t) * f (d t))) ≤
      L * (∑ i ∈ E, f i^2)^2 := by
  let W := ∑ i ∈ E, f i^2
  let S := fun t => f (a t)^2 * f (b t)^2 * f (c t)^2 +
                 f (a t)^2 * f (b t)^2 * f (d t)^2 +
                 f (a t)^2 * f (c t)^2 * f (d t)^2 +
                 f (b t)^2 * f (c t)^2 * f (d t)^2
  have hS : (∑ t ∈ U, S t) ≤ 4*W^3 := by
    have h1 := triple E U a b c f ha hb hc (by
      intro t ht u hu h1 h2 h3
      exact hi t ht u hu h1 h2 h3 (by have := he t ht; have := he u hu; omega))
    have h2 := triple E U a b d f ha hb hd (by
      intro t ht u hu h1 h2 h3
      exact hi t ht u hu h1 h2 (by have := he t ht; have := he u hu; omega) h3)
    have h3 := triple E U a c d f ha hc hd (by
      intro t ht u hu h1 h2 h3
      exact hi t ht u hu h1 (by have := he t ht; have := he u hu; omega) h2 h3)
    have h4 := triple E U b c d f hb hc hd (by
      intro t ht u hu h1 h2 h3
      exact hi t ht u hu (by have := he t ht; have := he u hu; omega) h1 h2 h3)
    unfold S W
    simp only [sum_add_distrib]
    linarith only [h1,h2,h3,h4]
  have hp : 0 < W := hw
  have haux : 6*L^2*W * (∑ t ∈ U, g t * (f (a t)*f (b t)*f (c t)*f (d t))) ≤
      2*W^3 * (∑ t ∈ U, g t^3) + L^3 * (∑ t ∈ U, S t) := by
    rw [mul_sum (s:=U),mul_sum (s:=U),mul_sum (s:=U),← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    have h := six_term _ _ _ _ (W*g t) L (hf (a t)) (hf (b t)) (hf (c t))
        (hf (d t)) (mul_nonneg hp.le (hg t ht)) hL.le
    unfold S
    linarith only [h]
  change _ ≤ L*W^2
  apply le_of_mul_le_mul_left _ (show 0 < 6*L^2*W by positivity)
  linarith only [haux,mul_le_mul_of_nonneg_left hS (show 0 ≤ L^3 by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ W^3 by positivity)]

end Weights

/-- The numerical sufficient condition for the normalized fourth trace.
The parameter X denotes the positive scale n/k^3. -/
theorem threshold (X W M G : ℝ) (hx : 0 < X) (hw : 0 < W)
    (hm : 146*X*W ≤ M) (hg : G ≤ 2*W*M + 21022*X*W^2) :
    X*G < M^2 := by
  have hp : 0 < X^2 * W^2 := by positivity
  have h0 : 0 < M := lt_of_lt_of_le (by positivity) hm
  have h1 := mul_le_mul_of_nonneg_right hm h0.le
  have h2 := mul_le_mul_of_nonneg_right hm (show 0 ≤ X*W by positivity)
  linarith only [hp,h1,h2,mul_le_mul_of_nonneg_left hg hx.le]

/-- With a single nonzero coefficient the matrix is supported on a partial
matching. Its fourth trace is the fourth-power sum of the entries. -/
theorem singleton_trace {ι : Type} [DecidableEq ι] (P : Finset ι) (A : ι → ι → ℝ)
    (hs : ∀ p r, A p r = A r p)
    (hm : ∀ p ∈ P, ∀ q ∈ P, ∀ t ∈ P, q ≠ t → A p q * A p t = 0) :
    gram P A = diagonal P A := by
  have hc (p) (hp : p ∈ P) (r : ι) : cross P A p r = 0 := by
    apply sum_eq_zero
    intro q hq
    apply sum_eq_zero
    intro t ht
    split
    · rfl
    · rename_i h
      rw [show A p q * A r q * (A p t * A r t) =
        (A p q * A p t) * (A r q * A r t) by ring,hm p hp q hq t ht h,zero_mul]
  have ho : oneRepeat P A = 0 := sum_eq_zero fun p hp => hc p hp p
  have hd : distinct P A = 0 := by
    apply sum_eq_zero
    intro p hp
    apply sum_eq_zero
    intro r _
    simp only [hc p hp,ite_self]
  rw [trace_split P A hs,ho,hd]
  ring

section Hankel

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def entry (E : Finset ℕ) (w : ℕ → ℝ) (p q : ℕ) :=
  if p+q ∈ E then w (p+q) else 0

def labels (u : Quad) : Quad :=
  (u.1+u.2.2.1, u.2.1+u.2.2.1, u.1+u.2.2.2, u.2.1+u.2.2.2)

def rectangles (P : Finset ℕ) : Finset Quad :=
  (P ×ˢ P ×ˢ P ×ˢ P).filter fun u => u.1 ≠ u.2.1 ∧ u.2.2.1 ≠ u.2.2.2

def tiles (E : Finset ℕ) : Finset Quad :=
  (E ×ˢ E ×ˢ E ×ˢ E).filter fun v =>
    v.1+v.2.2.2 = v.2.1+v.2.2.1 ∧ v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2.1

/-- The number of rectangles giving the specified four sum labels. -/
def multiplicity (P : Finset ℕ) (v : Quad) :=
  ((rectangles P).filter fun u => labels u = v).card

def labelProduct (w : ℕ → ℝ) (v : Quad) :=
  w v.1 * w v.2.1 * w v.2.2.1 * w v.2.2.2

lemma grouped (P E : Finset ℕ) (w : ℕ → ℝ) :
    distinct P (entry E w) =
      ∑ v ∈ tiles E, (multiplicity P v:ℝ) * labelProduct w v := by
  let A := entry E w
  let F := fun u : Quad => A u.1 u.2.2.1 * A u.2.1 u.2.2.1 *
    (A u.1 u.2.2.2 * A u.2.1 u.2.2.2)
  have flat : distinct P (entry E w) = ∑ u ∈ rectangles P, F u := by
    unfold distinct rectangles
    rw [sum_filter]
    simp_rw [sum_product]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro r _
    by_cases h : p = r
    · simp [h]
    simp only [cross,F,A,ne_eq,h,not_false_eq_true,true_and,ite_false,ite_not]
  have point (u : Quad) (hu : u ∈ rectangles P) :
      F u = ∑ v ∈ tiles E, if labels u = v then labelProduct w v else 0 := by
    obtain ⟨p,r,q,t⟩ := u
    obtain ⟨_,hpr,hqt⟩ := mem_filter.mp hu
    change p ≠ r at hpr
    change q ≠ t at hqt
    rw [sum_ite_eq]
    have h1 : p+q + (r+t) = r+q + (p+t) := by omega
    have h2 : p+q ≠ r+q := by omega
    have h3 : p+q ≠ p+t := by omega
    simp only [F,A,entry,tiles,labels,mem_filter,mem_product,ne_eq,h1,h2,h3,
      labelProduct,not_false_eq_true,and_true]
    by_cases ha : p+q ∈ E <;> by_cases hb : r+q ∈ E <;>
      by_cases hc : p+t ∈ E <;> by_cases hd : r+t ∈ E <;>
      simp only [ha,hb,hc,hd,ite_true,ite_false,and_true,and_false,
        mul_zero,zero_mul,mul_assoc]
  rw [flat,sum_congr rfl point,sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem rectangles_bound (P E : Finset ℕ) (w : ℕ → ℝ)
    {L : ℝ} (hL : 0 < L) (hw : 0 < ∑ i ∈ E, w i^2)
    (h3 : ∑ v ∈ tiles E, (multiplicity P v:ℝ)^3 ≤ L^3) :
    distinct P (entry E w) ≤ L * (∑ i ∈ E, w i^2)^2 := by
  rw [grouped]
  let f := fun i => |w i|
  have he (v) (hv : v ∈ tiles E) : v.1 ∈ E ∧ v.2.1 ∈ E ∧ v.2.2.1 ∈ E ∧ v.2.2.2 ∈ E := by
    simpa only [mem_product] using (mem_filter.mp hv).1
  have hh : ∀ t ∈ tiles E, t.1 + t.2.2.2 = t.2.1 + t.2.2.1 :=
    fun t ht => (mem_filter.mp ht).2.1
  have hi : ∀ t ∈ tiles E, ∀ u ∈ tiles E, t.1 = u.1 → t.2.1 = u.2.1 →
      t.2.2.1 = u.2.2.1 → t.2.2.2 = u.2.2.2 → t = u := by
    intro t _ u _ h1 h2 h3 h4
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  have hf : (∑ i ∈ E, f i^2) = ∑ i ∈ E, w i^2 := by simp [f,sq_abs]
  have main := four_labels E (tiles E) (·.1) (·.2.1) (·.2.2.1) (·.2.2.2)
    (fun v hv => (he v hv).1) (fun v hv => (he v hv).2.1)
    (fun v hv => (he v hv).2.2.1) (fun v hv => (he v hv).2.2.2)
    hh hi f (fun _ => abs_nonneg _) (fun v => (multiplicity P v:ℝ))
    (fun _ _ => Nat.cast_nonneg _) hL (by rw [hf]; exact hw) h3
  rw [hf] at main
  apply le_trans _ main
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [f,labelProduct,abs_mul] using le_abs_self (labelProduct w v)

end Hankel

def starts (P : Finset ℕ) (v : Quad) :=
  P.filter fun p => ∃ r ∈ P, ∃ q ∈ P, ∃ t ∈ P, p ≠ r ∧ q ≠ t ∧ labels (p,r,q,t) = v

/-- Once the first coordinate and all labels are known, the other three
coordinates are forced. This is the counting problem for the sieve. -/
lemma multiplicity_eq (P : Finset ℕ) (v : Quad) :
    multiplicity P v = (starts P v).card := by
  let S := (rectangles P).filter fun u => labels u = v
  have hi : Set.InjOn (fun u : Quad => u.1) (S : Set Quad) := by
    rintro ⟨p,r,q,t⟩ hu ⟨p',r',q',t'⟩ hu' h
    have he := (mem_filter.mp hu).2.trans (mem_filter.mp hu').2.symm
    simp only [labels,Prod.mk.injEq] at he
    change p = p' at h
    simp only [Prod.mk.injEq]
    omega
  have he : S.image (·.1) = starts P v := by
    ext p
    constructor
    · intro hp
      obtain ⟨⟨p,r,q,t⟩,hu,rfl⟩ := mem_image.mp hp
      obtain ⟨hh,hv⟩ := mem_filter.mp hu
      obtain ⟨hm,hpr,hqt⟩ := mem_filter.mp hh
      simp only [mem_product] at hm
      exact mem_filter.mpr ⟨hm.1,r,hm.2.1,q,hm.2.2.1,t,hm.2.2.2,hpr,hqt,hv⟩
    intro hp
    obtain ⟨hp,r,hr,q,hq,t,ht,hpr,hqt,hv⟩ := mem_filter.mp hp
    refine mem_image.mpr ⟨(p,r,q,t),mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hpr,hqt⟩,hv⟩,rfl⟩
    simp only [mem_product,hp,hr,hq,ht,and_self]
  rw [← he,card_image_of_injOn hi]
  rfl

lemma row_sum (P E : Finset ℕ) (w : ℕ → ℝ) (p : ℕ) :
    (∑ q ∈ P, entry E w p q ^ 2) ≤ (∑ i ∈ E, w i^2) := by
  let Q := P.filter fun q => p+q ∈ E
  have he : Q.image (p+·) ⊆ E := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hq).2
  have hi : Set.InjOn (p+·) (Q : Set ℕ) := fun _ _ _ _ h => add_left_cancel h
  have hh : (∑ i ∈ Q.image (p+·), w i^2) ≤ ∑ i ∈ E, w i^2 :=
    sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => sq_nonneg _)
  rw [sum_image hi] at hh
  apply le_trans _ hh
  unfold Q
  rw [sum_filter]
  apply le_of_eq
  apply sum_congr rfl
  intro q _
  unfold entry
  split <;> simp

/-- A finite trace estimate given only a cubic moment of the starting counts. -/
theorem hankel_trace (P E : Finset ℕ) (w : ℕ → ℝ)
    {L : ℝ} (hL : 0 < L) (hw : 0 < ∑ i ∈ E, w i^2)
    (h3 : ∑ v ∈ tiles E, ((starts P v).card:ℝ)^3 ≤ L^3) :
    gram P (entry E w) ≤ 2*(∑ i ∈ E, w i^2)*mass P (entry E w) + L*(∑ i ∈ E, w i^2)^2 := by
  have hs (p r) : entry E w p r = entry E w r p := by simp [entry,add_comm p r]
  apply (trace_upper P (entry E w) hs (fun p _ => row_sum P E w p)).trans
  apply add_le_add le_rfl
  apply rectangles_bound P E w hL hw
  simpa only [multiplicity_eq] using h3

end PrimeHankel
