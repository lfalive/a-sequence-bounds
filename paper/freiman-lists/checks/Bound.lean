import FreimanLists

/-! A stronger finite Sidon selection bound for at least 26 lists.
    The potential is multiplied by 500 throughout. -/

open FreimanLists SidonSubsets Finset
open scoped Classical
noncomputable section
namespace SidonListBound

def penalty (k y z : ℤ) := 13*(13*k-5*y)^2+500*z

lemma small (k s y z : ℤ) (hk : 26 ≤ k) (hs : 1 ≤ s) (hb : 10*s ≤ 9*k)
    (hc : y^2 ≤ (s-1)*(z+y)) (hz : 0 ≤ z) :
    2197*k^2 ≤ s*penalty k y z := by
  by_cases h1 : s = 1
  · subst s
    have hy : y = 0 := by nlinarith only [hc]
    subst y
    unfold penalty
    nlinarith only [hz]
  have hp : 0 < s-1 := by omega
  have ht : 0 ≤ 1537900*k^2-s*(1690000*k+250000) := by
    nlinarith only [hk,hb, mul_le_mul_of_nonneg_right hb (show 0 ≤ k by omega),
      mul_le_mul_of_nonneg_right hk (show 0 ≤ k by omega)]
  let d := s-1
  let a := 325*d+500
  have hd : 0 < d := hp
  have ha : 0 < a := by unfold a; omega
  have he :
      (4*a*d)*(s*penalty k y z-2197*k^2) =
        s*(2*a*y-d*(1690*k+500))^2 +
        d^2*(1537900*k^2-s*(1690000*k+250000)) +
        2000*s*a*((s-1)*(z+y)-y^2) := by
    unfold penalty a d
    ring
  have hg : 0 ≤ (4*a*d)*(s*penalty k y z-2197*k^2) := by
    rw [he]
    have : 0 ≤ (s-1)*(z+y)-y^2 := sub_nonneg.mpr hc
    positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hg (by positivity))

lemma large (k s y z : ℤ) (hk : 26 ≤ k) (hs : s ≤ k) (hb : 9*k ≤ 10*s)
    (hc : 4*y-6*(s-1) ≤ z) : 2197*k^2 ≤ s*penalty k y z := by
  have h : 13*(5200*k-3000*s)-1000 ≤ 13*penalty k y z := by
    unfold penalty
    nlinarith only [hc,sq_nonneg (13*(13*k-5*y)-200)]
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ s by omega),
    mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 3000*s-2200*k by omega),
    mul_le_mul_of_nonneg_right hk (show 0 ≤ k by omega),hk,hs]

variable {k n w : ℕ} {J : Finset ℕ}

def pairs (J : Finset ℕ) (L : ℕ → ℤ) := ∑ b ∈ J, (L b^2 - L b)
def score (J : Finset ℕ) (k : ℕ) (L : ℕ → ℤ) :=
  penalty k (∑ b ∈ J, L b) (pairs J L)

lemma pairs_nn (J : Finset ℕ) (L : ℕ → ℤ) : 0 ≤ pairs J L := by
  apply sum_nonneg
  intro b _
  rcases le_or_gt (L b) 0 with h | h
  · exact sub_nonneg.mpr (h.trans (sq_nonneg _))
  · nlinarith only [h]

lemma row (L : ℕ → ℤ) (hk : 26 ≤ k) (s : ℕ) (hs : s ≤ k)
    (ha : (active J L).card < s) :
    2197*(k:ℤ)^2 ≤ (s:ℤ)*score J k L := by
  let S := active J L
  have h1 : ∑ b ∈ S, L b = ∑ b ∈ J, L b :=
    sum_subset (filter_subset _ _) fun b hb hn => by
      by_contra h
      exact hn (mem_filter.mpr ⟨hb,h⟩)
  have h2 : ∑ b ∈ S, L b^2 = ∑ b ∈ J, L b^2 := by
    refine sum_subset (filter_subset _ _) fun b hb hn => ?_
    have hh : L b = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hb,h⟩)
    simp [hh]
  have hS : (S.card : ℤ) ≤ s-1 := by unfold S; omega
  unfold score
  by_cases hb : 10*(s:ℤ) ≤ 9*k
  · apply small _ _ _ _ (by omega) (by omega) hb _ (pairs_nn _ _)
    unfold pairs
    rw [sum_sub_distrib,sub_add_cancel,← h1,← h2]
    exact (sq_sum_le_card_mul_sum_sq (s:=S) (f:=L)).trans
      (mul_le_mul_of_nonneg_right hS (sum_nonneg fun _ _ => sq_nonneg _))
  · apply large _ _ _ _ (by omega) (by omega) (by omega)
    unfold pairs
    rw [sum_sub_distrib,← h1,← h2]
    have he (i) (_ : i ∈ S) : 5*L i-6 ≤ L i^2 := by
      rcases le_or_gt (L i) 2 with h | h <;> nlinarith only [h]
    have ht := sum_le_sum he
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ht
    omega


lemma assign (L : Fin k → ℕ → ℤ) (hk : 26 ≤ k)
    (h : ∑ i, score J k (L i) < 2197*(k:ℤ)^2) :
    ∃ b : Fin k → ℕ, Function.Injective b ∧ ∀ i, b i ∈ active J (L i) := by
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro S
  by_contra! hs
  have hp : 0 < (S.card : ℤ) := by exact_mod_cast Nat.zero_lt_of_lt hs
  have hh (i) (hi : i ∈ S) : 2197*(k:ℤ)^2 ≤ (S.card : ℤ)*score J k (L i) :=
    row (L i) hk _ (by simpa using card_le_univ S)
      ((card_le_card (show active J (L i) ⊆ S.biUnion (fun j => active J (L j)) from
         fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩)).trans_lt hs)
  have sum := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,← mul_sum] at sum
  have hn (i : Fin k) : 0 ≤ score J k (L i) := by
    unfold score penalty
    have := pairs_nn J (L i)
    positivity
  have hsub := sum_le_sum_of_subset_of_nonneg (f := fun i => score J k (L i))
    (subset_univ S) (fun i _ _ => hn i)
  exact (not_le.mpr ((mul_lt_mul_of_pos_left (hsub.trans_lt h) hp))) sum

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {B : ℕ → Finset F}

def entry (P : Finset F) (B : ℕ → Finset F) (r : F × F) (b : ℕ) : ℤ :=
  total P (B b) r

lemma raw_average {P : Finset F}
    (hP : P.card = n) (hn : 0 < n) (hd : (J : Set ℕ).PairwiseDisjoint B)
    (hb : ∀ b ∈ J, (B b).card = w) :
    let q : ℤ := Fintype.card F
    let u := (n : ℤ) * J.card * w
    ∑ r, score J k (entry P B r) ≤
      13*(13*k*q-5*u)^2 + 325*u*q + 500*J.card*((n:ℤ)*w)^2 := by
  intro q u
  let C := J.biUnion B
  have hc : C.card = J.card * w := by
    rw [show C = _ from rfl, card_biUnion hd, sum_eq_card_nsmul hb,smul_eq_mul]
  have ht (D : Finset F) :
      ∑ r, (total P D r : ℤ) = (n : ℤ) * (q * D.card) := by
    rw [← Nat.cast_sum,total_mass,hP]
    simp [q]
  have hs (D : Finset F) :
      ∑ r, (total P D r : ℤ)^2 =
      (n : ℤ) * (((n : ℤ)-1)*D.card^2+q*D.card) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) (total_square P D)
    rw [hP] at h
    push_cast [Nat.cast_sub hn] at h
    exact h
  have h1 (r : F × F) : ∑ b ∈ J, entry P B r b = (total P C r : ℤ) := by
    unfold entry
    rw [← Nat.cast_sum,combine_cells P hd]
  have h2 (b) (h : b ∈ J) :
      ∑ r, (entry P B r b^2-entry P B r b) =
      (n : ℤ)*((n:ℤ)-1)*w^2 := by
    unfold entry
    rw [sum_sub_distrib, hs, ht, hb b h]
    ring
  have h3 (r : F × F) :
      (13*(k:ℤ) - 5 * (total P C r : ℤ))^2 =
      169*(k:ℤ)^2 - 130*k * (total P C r : ℤ) + 25 * (total P C r : ℤ)^2 := by ring
  unfold score penalty pairs
  simp_rw [h1,h3]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul, ← mul_sum,
    ← mul_sum, ht, hs, hc, Nat.cast_mul, sum_comm, sum_eq_card_nsmul h2, nsmul_eq_mul]
  dsimp [u,q]
  nlinarith only [show 0 ≤ 325*(n:ℤ)*(J.card*w)^2+500*J.card*n*w^2 by positivity]

lemma round_score (k q u b v : ℤ) (hk : 26 ≤ k) (hb : 5*k < 2*b)
    (hq : 0 < q) (hu : u = b*v)
    (h₁ : 5*u ≤ 13*k*q) (h₂ : 13*k*q ≤ 5*u+q) :
    13*(13*k*q-5*u)^2+325*u*q+500*b*v^2 < 2197*k*q^2 := by
  have hp : 0 < b := by omega
  have he : (13*k*q-5*u)^2 ≤ q^2 := by nlinarith only [h₁,h₂,hq]
  have h3 : 5*u*q ≤ 13*k*q^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hq.le]
  have h4 : 25*u^2 ≤ 169*k^2*q^2 := by
    have : 0 ≤ u := by nlinarith only [h₂,mul_le_mul_of_nonneg_right hk hq.le,hq]
    nlinarith only [sq_le_sq₀ (show 0 ≤ 5*u by omega)
        (show 0 ≤ 13*k*q by omega) |>.mpr h₁]
  have hg : 13*b + 3380*k^2 < 1352*k*b := by
    nlinarith only [hk,hb,mul_le_mul_of_nonneg_right
      (show 5*k+1 ≤ 2*b by omega) (show 0 ≤ 1352*k-13 by omega)]
  apply lt_of_mul_lt_mul_left _ hp.le
  subst u
  nlinarith only [mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_left h3 hp.le,h4,
    mul_lt_mul_of_pos_right hg (show 0 < q^2 by positivity)]


theorem select_cells (P : Fin k → Finset F)
    (hP : ∀ i, (P i).card = n) (hd : (J : Set ℕ).PairwiseDisjoint B)
    (hb : ∀ b ∈ J, (B b).card = w) (hk : 26 ≤ k) (hn : 0 < n)
    (hJ : 5*k < 2*J.card)
    (h₁ : 5*(n*J.card*w) ≤ 13*k*Fintype.card F)
    (h₂ : 13*k*Fintype.card F ≤ 5*(n*J.card*w)+Fintype.card F) :
    ∃ (r : F × F) (b : Fin k → ℕ), Function.Injective b ∧
      ∀ i, b i ∈ J ∧ total (P i) (B (b i)) r ≠ 0 := by
  let q : ℤ := Fintype.card F
  have hq : 0 < q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α := F))
  have h (i) : ∑ r, score J k (entry (P i) B r) < 2197*k*q^2 := by
    apply lt_of_le_of_lt (raw_average (hP i) hn hd hb)
    exact round_score k q ((n:ℤ)*J.card*w) J.card ((n:ℤ)*w)
      (by exact_mod_cast hk) (by exact_mod_cast hJ) hq (by ring)
      (by dsimp [q]; exact_mod_cast h₁) (by dsimp [q]; exact_mod_cast h₂)
  have hw : ∃ r, ∑ i, score J k (entry (P i) B r) < 2197*(k:ℤ)^2 := by
    by_contra! hf
    have h1 := sum_le_sum (s := univ) (fun r _ => hf r)
    have h2 := sum_lt_sum_of_nonempty (s := univ)
      (by exact ⟨⟨0,by omega⟩,mem_univ _⟩) (fun i _ => h i)
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul,sum_comm] at h1
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at h2
    have h3 := h1.trans_lt h2
    dsimp [q] at h3
    nlinarith only [h3]
  obtain ⟨r,hr⟩ := hw
  obtain ⟨b,hb',hactive⟩ := assign (L := fun i => entry (P i) B r) hk hr
  refine ⟨r,b,hb',fun i => ?_⟩
  obtain ⟨hi, ht⟩ := mem_filter.mp (hactive i)
  exact ⟨hi,fun he => ht (by simp [entry,he])⟩

theorem labels {m : ℕ} (hj : J ⊆ range m)
    (A : Fin k → Finset ℕ) (hA : ∀ i, (A i).card = n)
    (hk : 26 ≤ k) (hJ : 5*k < 2*J.card) (hn : 0 < n)
    (hsize : 26*k*m ≤ 5*n*J.card) :
    ∃ (x b : Fin k → ℕ), Function.Injective b ∧
      (∀ i, x i ∈ A i ∧ b i ∈ J) ∧
      ∀ i j u v, x i + x j = x u + x v → b i+b j ≡ b u+b v [MOD m] := by
  let U := univ.biUnion A
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes
    (U.sup id + 1 + 5*n*J.card)
  let _ : Fact q.Prime := ⟨hprime⟩
  let w := 13*k*q / (5*n*J.card)
  have hd : 0 < 5*n*J.card := by
    have hj' : 0 < J.card := by omega
    positivity
  have hw : 5*n*J.card*w ≤ 13*k*q := Nat.mul_div_le _ _
  have hl : 2*m*w ≤ q := by
    apply le_of_mul_le_mul_left _ hd
    nlinarith only [Nat.mul_le_mul_left (2*m) hw,Nat.mul_le_mul_right q hsize]
  have hu : 13*k*q ≤ 5*(n*J.card*w)+q := by
    have h := Nat.mod_add_div (13*k*q) (5*n*J.card)
    have h' := Nat.mod_lt (13*k*q) hd
    have h'' : 5*n*J.card ≤ q := by omega
    unfold w
    nlinarith only [h,h',h'']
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
  obtain ⟨r,b,hi,hb⟩ := select_cells P hc hD
    (fun _ h => cell_size hl (mem_range.mp (hj h))) hk hn hJ
    (by rw [ZMod.card]; nlinarith only [hw]) (by rwa [ZMod.card])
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


theorem sidon_lists_thirteen {p : ℕ} (hp : Nat.Prime p)
    (A : Fin k → Finset ℤ) (hA : ∀ i, n ≤ (A i).card)
    (hk : 26 ≤ k) (hJ : 5*k < 2*(p-1)) (hsize : 26*k*p ≤ 5*n) :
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
  have hn : 0 < n := by
    have := Nat.mul_pos (show 0 < 26*k by omega) hp.pos
    omega
  obtain ⟨x,b,hi,hb,he⟩ := labels
    hj P hc hk (by rwa [hv]) hn
      (by rw [hv]; nlinarith only [Nat.mul_le_mul_right (p-1) hsize])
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


#print axioms sidon_lists_thirteen

example (A : Fin 31 → Finset ℤ) (h : ∀ i, 12735 ≤ (A i).card) :
    ∃ x : Fin 31 → ℤ, (∀ i, x i ∈ A i) ∧ ∀ i j u v, x i + x j = x u + x v →
      (i = u ∧ j = v) ∨ (i = v ∧ j = u) :=
  sidon_lists_thirteen (p := 79) (by decide) A h (by decide) (by decide) (by decide)

end SidonListBound
