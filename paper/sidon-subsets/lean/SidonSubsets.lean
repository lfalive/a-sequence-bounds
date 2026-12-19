module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

/-! Finite subset bounds via pairwise independent affine maps.
    The main integer theorem is `SidonSubsets.sidon_int`. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace SidonSubsets

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def affine (r : F × F) (x : F) := r.1*x+r.2
def hit (B : Finset F) (x : F) (r : F × F) : ℕ := if affine r x ∈ B then 1 else 0
def total (P B : Finset F) (r : F × F) : ℕ := ∑ x ∈ P, hit B x r

omit [DecidableEq F] in
lemma joint_bijection {x y : F} (h : x ≠ y) :
    Function.Bijective (fun r : F × F => (affine r x, affine r y)) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨a,b⟩ ⟨c,d⟩ hh
  change (a*x+b,a*y+b) = (c*x+d,c*y+d) at hh
  obtain ⟨hx,hy⟩ := Prod.mk.inj hh
  have he : a*(x-y) = c*(x-y) := calc
    _ = (a*x+b)-(a*y+b) := by ring
    _ = (c*x+d)-(c*y+d) := by rw [hx,hy]
    _ = _ := by ring
  have ha := mul_right_cancel₀ (sub_ne_zero.mpr h) he
  subst c
  exact Prod.ext rfl (add_left_cancel hx)

lemma single_mass (B : Finset F) (x : F) :
    ∑ r : F × F, hit B x r = Fintype.card F * B.card := by
  rw [Fintype.sum_prod_type]
  have h (a : F) : ∑ b : F, hit B x (a,b) = B.card := by
    let g (z : F) : ℕ := if z ∈ B then 1 else 0
    change ∑ b : F, g (a*x+b) = _
    exact (Equiv.sum_comp (Equiv.addLeft (a*x)) g).trans (by simp [g])
  simp_rw [h]
  simp

lemma joint_mass (B : Finset F) {x y : F} (h : x ≠ y) :
    ∑ r : F × F, hit B x r * hit B y r = B.card^2 := by
  let g (z : F) : ℕ := if z ∈ B then 1 else 0
  let f (s : F × F) := g s.1 * g s.2
  let e := Equiv.ofBijective _ (joint_bijection h)
  change ∑ r, f (e r) = _
  rw [e.sum_comp,Fintype.sum_prod_type]
  have hg : ∑ z : F, g z = B.card := by simp [g]
  simp only [f,← Finset.mul_sum,hg,← Finset.sum_mul,sq]

theorem total_mass (P B : Finset F) :
    ∑ r, total P B r = P.card * (Fintype.card F * B.card) := by
  unfold total
  rw [sum_comm]
  simp [single_mass]

theorem total_square (P B : Finset F) :
    ∑ r, (total P B r)^2 = P.card * ((P.card-1)*B.card^2+Fintype.card F*B.card) := by
  simp only [total,sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine (sum_congr rfl ?_).trans (show ∑ _ ∈ P,
    ((P.card-1)*(B.card*B.card)+Fintype.card F*B.card) = _ by simp)
  intro x hx
  rw [sum_comm,← sum_erase_add _ _ hx]
  have h₁ : ∑ y ∈ P.erase x, ∑ r, hit B y r * hit B x r = (P.card-1)*(B.card*B.card) := by
    rw [sum_eq_card_nsmul (b:=B.card^2) (fun y hy =>
      joint_mass B (mem_erase.mp hy).1),card_erase_of_mem hx]
    simp [sq]
  have h₂ (r) : hit B x r * hit B x r = hit B x r := by unfold hit;split <;> simp
  simp only [h₁,h₂,single_mass]

variable {q k w i : ℕ}

def cell (q k w i : ℕ) := (range w).image (fun t => ((i+k*t : ℕ) : ZMod q))

lemma cell_range {t : ℕ} (hi : i < k) (ht : t < w) :
    i+k*t < k*w := by
  have h := Nat.mul_le_mul_left k (show t+1 ≤ w from ht)
  rw [mul_add,mul_one] at h
  omega

lemma small_cast [NeZero q] {x y : ℕ} (hx : x < q) (hy : y < q)
    (he : (x : ZMod q) = (y : ZMod q)) : x = y := by
  have hh := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] at hh

lemma cell_size [NeZero q] (hq : 2*k*w ≤ q) (hi : i < k) : (cell q k w i).card = w := by
  rw [cell,card_image_iff.mpr,card_range]
  intro x hx y hy he
  have h1 := cell_range hi (mem_range.mp hx)
  have h2 := cell_range hi (mem_range.mp hy)
  rw [mul_assoc] at hq
  have hs : i+k*x=i+k*y := small_cast (by omega) (by omega) he
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by omega)

lemma decode_cell [NeZero q] {z : ZMod q} (hq : 2*k*w ≤ q) (hi : i < k)
    (h : z ∈ cell q k w i) : z.val < k*w ∧ z.val % k = i := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  have he := cell_range hi (mem_range.mp ht)
  rw [mul_assoc] at hq
  rw [ZMod.val_natCast_of_lt (show i+k*t < q by omega),Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi]
  exact ⟨he,rfl⟩

variable {S : Finset ℕ}

lemma lift_sums [Fact q.Prime] (r : ZMod q × ZMod q) (hq : 2*k*w ≤ q)
    (hs : S ⊆ range k) {f : ℕ → ℕ} (h : ∀ i ∈ S, affine r (f i) ∈ cell q k w i) :
    ∀ i ∈ S, ∀ j ∈ S, ∀ a ∈ S, ∀ b ∈ S,
    f i + f j = f a + f b → i+j ≡ a+b [MOD k] := by
  let v (i : ℕ) := (affine r (f i)).val
  have hv (i) (hi : i ∈ S) : v i < k*w ∧ v i % k = i := decode_cell hq (mem_range.mp (hs hi)) (h i hi)
  intro a ha b hb x hx y hy he
  have hh : ((v a + v b : ℕ) : ZMod q) = ((v x + v y : ℕ) : ZMod q) := by
    simp only [Nat.cast_add,v,ZMod.natCast_zmod_val,affine]
    have ht := congrArg (fun z : ℕ => (z : ZMod q)) he
    simp only [Nat.cast_add] at ht
    calc
      _ = r.1*((f a : ZMod q)+f b)+2*r.2 := by ring
      _ = r.1*((f x : ZMod q)+f y)+2*r.2 := by rw [ht]
      _ = _ := by ring
  have e1 := hv a ha
  have e2 := hv b hb
  have e3 := hv x hx
  have e4 := hv y hy
  rw [mul_assoc] at hq
  have hs : v a+v b=v x+v y := small_cast (by omega) (by omega) hh
  have hm := congrArg (· % k) hs
  rwa [Nat.add_mod,Nat.add_mod (v x),e1.2,e2.2,e3.2,e4.2] at hm

/-! Two terms of inclusion-exclusion, with all denominators cleared. -/

lemma two_terms (n : ℕ) : 3*n ≤ n^2 + 2*(if n=0 then 0 else 1) := by
  by_cases hn : n=0
  · simp [hn]
  rw [ite_eq_right hn]
  by_cases hl : n=1
  · simp [hl]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  rw [ht]
  nlinarith only [Nat.zero_le t,Nat.zero_le (t^2)]

def covered (P B : Finset F) (r : F × F) : ℕ :=
  if total P B r = 0 then 0 else 1

lemma coverage (P B : Finset F) :
    2*P.card*Fintype.card F*B.card ≤
    2*(∑ r, covered P B r) + P.card*(P.card-1)*B.card^2 := by
  have h := sum_le_sum (s:=univ) (fun r _ => two_terms (total P B r))
  rw [← mul_sum,sum_add_distrib,← mul_sum,total_mass,total_square] at h
  unfold covered
  nlinarith only [h]

def occupied (J : Finset ℕ) (P B : ℕ → Finset F) (r : F × F) : Finset ℕ :=
  J.filter (fun i => total (P i) (B i) r ≠ 0)

lemma occupancy {n : ℕ} (J : Finset ℕ) (P B : ℕ → Finset F)
    (hp : ∀ i ∈ J, (P i).card = n) (hb : ∀ i ∈ J, (B i).card = w) :
    ∃ r, J.card*(2*n*Fintype.card F*w) ≤
      2*(Fintype.card F*Fintype.card F)*(occupied J P B r).card +
        J.card*(n*(n-1)*w^2) := by
  have h (i : ℕ) (hi : i ∈ J) : 2*n*Fintype.card F*w ≤
      2*(∑ r, covered (P i) (B i) r) + n*(n-1)*w^2 := by
    simpa only [hp i hi,hb i hi] using coverage (P i) (B i)
  have hh := sum_le_sum h
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,sum_comm] at hh
  obtain ⟨r,_,hr⟩ := exists_max_image univ
    (fun r => (occupied J P B r).card) univ_nonempty
  refine ⟨r,hh.trans (Nat.add_le_add_right ?_ _)⟩
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have ha (t : F × F) (_ : t ∈ univ) :
      (∑ i ∈ J, covered (P i) (B i) t) ≤ (occupied J P B r).card := by
    simpa only [occupied,card_filter,ne_eq,ite_not,covered] using hr t (mem_univ _)
  simpa only [card_univ,Fintype.card_prod,smul_eq_mul] using
    sum_le_card_nsmul _ _ _ ha

/-! A finite rounding argument in place of a limiting prime. -/
lemma round_bound {u v n : ℕ} (hv : v ≤ u)
    (hw : 24*k^2*u < w) (hl : 2*k*w ≤ q) (hu : q < 2*k*w+2*k)
    (hm : u*(2*n*q*w) ≤ 2*(q*q)*v + u*(n*(n-1)*w^2)) :
    4*k*n*u ≤ 8*k^2*v + u*n*(n-1) := by
  have hw' : 0 < w := by omega
  have hq : q*q ≤ 4*k^2*w^2 + 12*k^2*w := by
    nlinarith only [Nat.mul_le_mul hu.le hu,
      Nat.mul_le_mul_left (4*k^2) (show 1 ≤ w from hw')]
  have hc : 2*(q*q)*v < (8*k^2*v+1)*w^2 := by
    nlinarith only [Nat.mul_le_mul_right v hq, Nat.mul_lt_mul_of_pos_right
      ((Nat.mul_le_mul_left (24*k^2) hv).trans_lt hw) hw']
  by_contra! hf
  have hf' : 8*k^2*v + u*n*(n-1)+1 ≤ 4*k*n*u := hf
  nlinarith only [hc,hm,Nat.mul_le_mul_left (u*2*n*w) hl,
    Nat.mul_le_mul_right (w^2) hf']

/-- A partial choice from prescribed lists with a Freiman map to the indices. -/
theorem partial_choice {n : ℕ} (J : Finset ℕ) (A : ℕ → Finset ℕ)
    (hk : 0 < k) (hj : J ⊆ range k) (hn : ∀ i ∈ J, (A i).card = n) :
    ∃ I ⊆ J, ∃ f : ℕ → ℕ, (∀ i ∈ I, f i ∈ A i) ∧
      (∀ i ∈ I, ∀ j ∈ I, ∀ a ∈ I, ∀ b ∈ I,
        f i + f j = f a + f b → i+j ≡ a+b [MOD k]) ∧
      4*k*n*J.card ≤ 8*k^2*I.card + J.card*n*(n-1) := by
  let U := J.biUnion A
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes
    (U.sup id + 1 + 2*k*(24*k^2*J.card+1))
  let _ : Fact q.Prime := ⟨hprime⟩
  let w := q / (2*k)
  have ht : 0 < 2*k := by omega
  have hw : 24*k^2*J.card+1 ≤ w := (Nat.le_div_iff_mul_le ht).mpr (by rw [mul_comm];omega)
  have hl : 2*k*w ≤ q := Nat.mul_div_le q (2*k)
  have hu : q < 2*k*w+2*k := by
    have hh := Nat.mod_add_div q (2*k)
    have := Nat.mod_lt q ht
    unfold w
    omega
  have hs (x) (hx : x ∈ U) : x < q := by
    have hx' : x ≤ U.sup id := le_sup (f:=id) hx
    omega
  let P (i : ℕ) := (A i).image (fun x : ℕ => (x : ZMod q))
  have hc (i) (hi : i ∈ J) : (P i).card = n := by
    rw [← hn i hi]
    exact card_image_iff.mpr fun x hx y hy =>
      small_cast (hs x (mem_biUnion.mpr ⟨i,hi,hx⟩)) (hs y (mem_biUnion.mpr ⟨i,hi,hy⟩))
  obtain ⟨r,hr⟩ := occupancy J P (cell q k w) hc
    (fun _ hi => cell_size hl (mem_range.mp (hj hi)))
  rw [ZMod.card] at hr
  let I := occupied J P (cell q k w) r
  have hi : I ⊆ J := filter_subset _ _
  have pick (i) : ∃ x : ℕ, i ∈ I → x ∈ A i ∧ affine r x ∈ cell q k w i := by
    by_cases h : i ∈ I
    · have hz := (mem_filter.mp h).2
      have he : ∃ z ∈ P i, affine r z ∈ cell q k w i := by
        by_contra! hf
        exact hz (sum_eq_zero fun z hzp => ite_eq_right (hf z hzp))
      obtain ⟨z,hz',hb⟩ := he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
      exact ⟨x,fun _ => ⟨hx,hb⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  let f := fun i => (pick i).choose
  exact ⟨I,hi,f,fun i hx => ((pick i).choose_spec hx).1,
    lift_sums (f:=f) r hl (hi.trans hj) (fun i hx => ((pick i).choose_spec hx).2),
    round_bound (card_le_card hi) hw hl hu hr⟩

/-! Ruzsa's cyclic construction and its application to arbitrary sets. -/

def CyclicSidon (J : Finset ℕ) (m : ℕ) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, ∀ a ∈ J, ∀ b ∈ J,
    i+j ≡ a+b [MOD m] → i=a ∨ i=b

omit [Fintype F] [DecidableEq F] in
lemma roots_pair {x y a b : F} (hs : x+y=a+b) (hp : x*y=a*b) :
    x=a ∨ x=b := by
  have hz : (x-a)*(x-b)=0 := by
    linear_combination x*hs - hp
  simpa only [mul_eq_zero,sub_eq_zero] using hz

theorem ruzsa (p : ℕ) (hp : Nat.Prime p) :
    ∃ J ⊆ range (p*(p-1)), J.card = p-1 ∧ CyclicSidon J (p*(p-1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  have hc : p.Coprime (p-1) := (Nat.coprime_self_sub_right hp.one_lt.le).mpr
    (Nat.coprime_one_right _)
  let r (i : ℕ) : ℕ := (Nat.chineseRemainder hc (↑(g^i) : ZMod p).val i).val
  have hl (i : ℕ) : r i < p*(p-1) := Nat.chineseRemainder_lt_mul hc _ _ hp.ne_zero
    (Nat.sub_ne_zero_of_lt hp.one_lt)
  have ha (i : ℕ) : (r i : ZMod p) = ↑(g^i) := by
    have h := (Nat.chineseRemainder hc (↑(g^i) : ZMod p).val i).property.1
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h).trans (ZMod.natCast_zmod_val _)
  have hb (i : ℕ) : r i ≡ i [MOD p-1] :=
    (Nat.chineseRemainder hc (↑(g^i) : ZMod p).val i).property.2
  have hi : Set.InjOn (fun i : ℕ => (↑(g^i) : ZMod p)) (↑(range (p-1))) := by
    intro a ah b bh e
    have h := (pow_eq_pow_iff_modEq (x:=g)).mp (Units.ext e)
    rw [hg] at h
    exact h.eq_of_lt_of_lt (mem_range.mp ah) (mem_range.mp bh)
  refine ⟨(range (p-1)).image r,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hl _)
  · rw [card_image_iff.mpr,card_range]
    intro a ah b bh e
    exact hi ah bh (by dsimp only; rw [← ha,← ha,e])
  intro x hx y hy a hA b hB e
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hA
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hB
  obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr e
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_add,ha,ha,ha,ha] at h₁
  have h : i+j ≡ u+v [MOD p-1] :=
    ((hb i).add (hb j)).symm.trans (h₂.trans ((hb u).add (hb v)))
  have ht : g^i*g^j = g^u*g^v := by
    rw [← pow_add,← pow_add,pow_eq_pow_iff_modEq,hg]
    exact h
  have hm := congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) ht
  simp only [Units.val_mul] at hm
  exact (roots_pair h₁ hm).imp (fun he => congrArg r (hi hi' hu he))
    (fun he => congrArg r (hi hi' hv he))

theorem sidon_nat (A : Finset ℕ) (p : ℕ) (hp : Nat.Prime p) :
    ∃ B ⊆ A, (∀ x ∈ B, ∀ y ∈ B, ∀ a ∈ B, ∀ b ∈ B,
      x+y=a+b → x=a ∨ x=b) ∧
      4*(p*(p-1))*A.card*(p-1) ≤
        8*(p*(p-1))^2*B.card + (p-1)*A.card*(A.card-1) := by
  obtain ⟨J,hj,hc,hs⟩ := ruzsa p hp
  obtain ⟨I,hi,f,hf,he,ht⟩ := partial_choice (n:=A.card) J (fun _ => A)
    (Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)) hj (fun _ _ => rfl)
  have hinj : Set.InjOn f ↑I := by
    intro i h j h' e
    have hm := he i h i h i h j h' (by rw [e])
    exact (Nat.ModEq.add_left_cancel' i hm).eq_of_lt_of_lt
      (mem_range.mp (hj (hi h))) (mem_range.mp (hj (hi h')))
  refine ⟨I.image f,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact hf i h
  · intro x hx y hy a ha b hb e
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact (hs i (hi hi') j (hi hj') u (hi hu) v (hi hv)
      (he i hi' j hj' u hu v hv e)).imp (congrArg f) (congrArg f)
  rw [card_image_iff.mpr hinj]
  rw [hc] at ht
  exact ht

/-- Unconditional finite lower bound for arbitrary finite sets of integers. -/
theorem sidon_int (A : Finset ℤ) (p : ℕ) (hp : Nat.Prime p) :
    ∃ B ⊆ A, (∀ x ∈ B, ∀ y ∈ B, ∀ a ∈ B, ∀ b ∈ B,
      x+y=a+b → x=a ∨ x=b) ∧
      4*(p*(p-1))*A.card*(p-1) ≤
        8*(p*(p-1))^2*B.card + (p-1)*A.card*(A.card-1) := by
  let t : ℤ := ↑(A.sup Int.natAbs : ℕ)
  let f (x : ℤ) := (x+t).toNat
  let g (y : ℕ) : ℤ := y-t
  have ha (x) (hx : x ∈ A) : g (f x) = x := by
    have hh : x.natAbs ≤ A.sup Int.natAbs := le_sup hx
    unfold g f t
    omega
  have hi : Set.InjOn f ↑A := fun x hx y hy e =>
    (ha x hx).symm.trans ((congrArg g e).trans (ha y hy))
  have hj : Function.Injective g := by
    intro x y h
    unfold g at h
    omega
  obtain ⟨B,hb,hs,ht⟩ := sidon_nat (A.image f) p hp
  refine ⟨B.image g,?_,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hb hz)
    rwa [ha y hy]
  · intro x hx y hy a ha' b hb' e
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb'
    exact (hs i hi' j hj' u hu v hv (by unfold g at e; omega)).imp
      (congrArg g) (congrArg g)
  rw [card_image_of_injective _ hj]
  rwa [card_image_iff.mpr hi] at ht

end SidonSubsets
