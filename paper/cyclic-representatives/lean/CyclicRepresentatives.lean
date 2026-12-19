module

public import SidonSubsets
public import Mathlib.NumberTheory.Bertrand

/-! Complete choices indexed by a cyclic group. Every additive equality
    between representatives must induce an equality of the index sums.
    The main finite result is `CyclicRepresentatives.from_template`. -/

@[expose] public section

open Finset SidonSubsets
open scoped Classical
noncomputable section
namespace CyclicRepresentatives

variable {k q m T w : ℕ} {J : Finset ℕ}

def Represents (A : Finset ℕ) (k : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i < k, f i ∈ A) ∧
  ∀ i < k, ∀ j < k, ∀ u < k, ∀ v < k,
    f i + f j = f u + f v → i+j ≡ u+v [MOD k]

lemma distinct {A : Finset ℕ} {f : ℕ → ℕ} {i j : ℕ}
    (hf : Represents A k f) (hi : i < k) (hj : j < k) (he : f i = f j) :
    i = j := by
  have hh := hf.2 i hi i hi i hi j hj (by rw [he])
  exact (Nat.ModEq.add_left_cancel' i hh).eq_of_lt_of_lt hi hj

/-! Arithmetic and geometric means in a form with no division.
    Move mass from a term above the mean to one below the mean. -/

lemma product_bound (J : Finset ℕ) (f : ℕ → ℕ) (M : ℕ)
    (hs : (∑ j ∈ J, f j) ≤ J.card*M) :
    (∏ j ∈ J, f j) ≤ M^J.card := by
  induction J using Finset.strongInductionOn generalizing f with
  | _ J ih =>
    by_cases h : ∀ j ∈ J, f j ≤ M
    · exact (prod_le_prod h).trans_eq (prod_const _)
    push Not at h
    obtain ⟨a,ha,hh⟩ := h
    obtain ⟨b,hb,hl⟩ := exists_le_of_sum_le (f:=f) (g:=fun _ => M)
      (show J.Nonempty from ⟨a,ha⟩) (by simpa using hs)
    have hn : b ≠ a := by intro he;subst b;omega
    have hb' : b ∈ J.erase a := mem_erase.mpr ⟨hn,hb⟩
    let K := (J.erase a).erase b
    let g (j : ℕ) := if j=b then f a+f b-M else f j
    have hK (j : ℕ) (hj : j ∈ K) : g j = f j := ite_eq_right (mem_erase.mp hj).1
    have hg : g b = f a+f b-M := by simp [g]
    have hc : J.card = (J.erase a).card+1 := by
      rw [card_erase_of_mem ha,Nat.sub_add_cancel (card_pos.mpr ⟨a,ha⟩)]
    have hsum : (∑ j ∈ J.erase a, g j) ≤ (J.erase a).card*M := by
      rw [← sum_erase_add _ _ ha,← sum_erase_add _ _ hb',hc,add_mul,one_mul] at hs
      rw [← sum_erase_add _ _ hb',sum_congr (s₁:=K) rfl hK,hg]
      change (∑ j ∈ (J.erase a).erase b, f j)+(f a+f b-M) ≤ (J.erase a).card*M
      omega
    have hprod := Nat.mul_le_mul_right M (ih (J.erase a) (erase_ssubset ha) g hsum)
    rw [← prod_erase_mul _ _ hb',prod_congr (s₁:=K) rfl hK,hg] at hprod
    rw [← prod_erase_mul _ _ ha,← prod_erase_mul _ _ hb',hc,pow_succ]
    apply le_trans _ hprod
    rw [mul_assoc,mul_assoc]
    apply Nat.mul_le_mul_left
    have hd := Nat.sub_add_cancel (show M ≤ f a+f b by omega)
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hh.le
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hl
    nlinarith only [congrArg (M * ·) hd,congrArg (· * (f b)) hx,
      congrArg (· * M) hx,congrArg (x * ·) hy,Nat.zero_le (x*y)]

lemma mean_product (J : Finset ℕ) (f : ℕ → ℕ) :
    J.card^J.card * (∏ j ∈ J, f j) ≤ (∑ j ∈ J, f j)^J.card := by
  have h := product_bound J (fun j => J.card*f j) (∑ j ∈ J, f j) (by rw [mul_sum])
  rwa [prod_mul_distrib,prod_const] at h

/-! Each row has its own translation of the cyclic labels. Choose these
    one at a time to minimize the number still uncovered. -/

def skipped (U E : Finset ℕ) (k d : ℕ) := U.filter (fun i => (i+d)%k ∈ E)

lemma shift_sum (k : ℕ) (U E : Finset ℕ) :
    (∑ d ∈ range k, (skipped U E k d).card) ≤ U.card*E.card := by
  have hs (i : ℕ) :
      (∑ d ∈ range k, if (i+d)%k ∈ E then 1 else 0) ≤ E.card := by
    rw [← card_filter]
    let V := (range k).filter (fun d => (i+d)%k ∈ E)
    have h : V.image (fun d => (i+d)%k) ⊆ E := by
      intro x hx
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hd).2
    have hinj : Set.InjOn (fun d => (i+d)%k) ↑V := by
      intro x hx y hy e
      exact (Nat.ModEq.add_left_cancel' i (show i+x ≡ i+y [MOD k] from e)).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
    exact (card_image_iff.mpr hinj).symm.le.trans (card_le_card h)
  simp only [skipped,card_filter]
  rw [sum_comm]
  exact sum_le_card_nsmul _ _ _ (fun i _ => hs i)

lemma shift_bound (hk : 0 < k) (U E : Finset ℕ) :
    ∃ d, (skipped U E k d).card * k ≤ U.card * E.card := by
  have hh := shift_sum k U E
  obtain ⟨d,_,hd⟩ := exists_min_image (range k) (fun d => (skipped U E k d).card)
    (nonempty_range_iff.mpr hk.ne')
  refine ⟨d,le_trans ?_ hh⟩
  simpa only [sum_const,card_range,smul_eq_mul,mul_comm] using
    (sum_le_sum (s:=range k) (fun i hi => hd i hi))

def uncovered (k : ℕ) (E : ℕ → Finset ℕ) (J : Finset ℕ) (d : ℕ → ℕ) :=
  (range k).filter (fun i => ∀ a ∈ J, (i+d a)%k ∈ E a)

lemma greedy (hk : 0 < k) (E : ℕ → Finset ℕ) (J : Finset ℕ) :
    ∃ d, (uncovered k E J d).card * k^J.card ≤ k*∏ a ∈ J, (E a).card := by
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [uncovered]⟩
  | @insert a J ha ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨z,hz⟩ := shift_bound hk (uncovered k E J d) (E a)
    let e (i : ℕ) := if i=a then z else d i
    have hs : uncovered k E (insert a J) e ⊆ skipped (uncovered k E J d) (E a) k z := by
      intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,?_⟩
      · intro b hb
        have hne : b ≠ a := by intro he;subst b;contradiction
        simpa only [e,ite_eq_right hne] using h b (mem_insert_of_mem hb)
      simpa [e] using h a (mem_insert_self _ _)
    refine ⟨e,?_⟩
    rw [card_insert_of_notMem ha,pow_succ,prod_insert ha]
    have h := (Nat.mul_le_mul_right k (card_le_card hs)).trans hz
    nlinarith only [Nat.mul_le_mul_right (k^J.card) h,Nat.mul_le_mul_right (E a).card hd]

def Balanced (J : Finset ℕ) (m : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J, ∀ e ∈ J, a+b ≡ c+e [MOD m] →
    a+b=c+e ∧ d a+d b=d c+d e

def Template (J : Finset ℕ) (m : ℕ) : Prop :=
  J.Nonempty ∧ J ⊆ range m ∧
    ∀ k : ℕ, 0 < k → ∀ E : ℕ → Finset ℕ,
    k*(∏ a ∈ J, (E a).card) < k^J.card →
      ∃ d : ℕ → ℕ, Balanced J m d ∧ ∀ i < k, ∃ a ∈ J, (i+d a)%k ∉ E a

lemma sidon_template (hJ : J.Nonempty) (hj : J ⊆ range m)
    (hs : CyclicSidon J m) : Template J m := by
  refine ⟨hJ,hj,?_⟩
  intro k hk E h
  obtain ⟨d,hd⟩ := greedy hk E J
  refine ⟨d,?_,?_⟩
  · intro a ha b hb c hc e he h₁
    rcases hs a ha b hb c hc e he h₁ with h'|h'
    · subst c
      have := (Nat.ModEq.add_left_cancel' a h₁).eq_of_lt_of_lt
        (mem_range.mp (hj hb)) (mem_range.mp (hj he))
      subst e
      exact ⟨rfl,rfl⟩
    subst e
    rw [add_comm c] at h₁
    have := (Nat.ModEq.add_left_cancel' a h₁).eq_of_lt_of_lt
      (mem_range.mp (hj hb)) (mem_range.mp (hj hc))
    subst c
    exact ⟨add_comm _ _,add_comm _ _⟩
  intro i hi
  by_contra! hf
  have hu : 1 ≤ (uncovered k E J d).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hf⟩⟩
  have hp := (Nat.mul_le_mul_right (k^J.card) hu).trans hd
  rw [one_mul] at hp
  exact h.not_ge hp

lemma complete (hk : 0 < k) (hs : Template J m) (E : ℕ → Finset ℕ)
    (hE : (∑ a ∈ J, (E a).card) < T)
    (ht : k*(T-1)^J.card < (J.card*k)^J.card) :
    ∃ d : ℕ → ℕ, Balanced J m d ∧ ∀ i < k, ∃ a ∈ J, (i+d a)%k ∉ E a := by
  apply hs.2.2 k hk E
  have hh := (mean_product J (fun a => (E a).card)).trans
    (Nat.pow_le_pow_left (show (∑ a ∈ J, (E a).card) ≤ T-1 by omega) _)
  rw [Nat.mul_pow] at ht
  apply Nat.lt_of_mul_lt_mul_left (a:=J.card^J.card)
  nlinarith only [Nat.mul_le_mul_left k hh,ht]

/-! Occupancy. Pairwise independence gives a second-moment bound
    for the probability that one slot is missed. -/

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def emptyMaps (P B : Finset F) :=
  (univ : Finset (F × F)).filter (fun r => total P B r = 0)

lemma miss_bound {Z : ℕ} {P B : Finset F}
    (hp : 0 < P.card) (hb : 0 < B.card)
    (hc : (Z-T)*((P.card-1)*B.card+Fintype.card F) < Z*(P.card*B.card)) :
    Z*(emptyMaps P B).card < T*(Fintype.card F*Fintype.card F) := by
  let G := (univ : Finset (F × F)).filter (fun r => total P B r ≠ 0)
  have he : (emptyMaps P B).card + G.card = Fintype.card F * Fintype.card F :=
    (card_filter_add_card_filter_not (s:=univ) (fun r => total P B r = 0)).trans
      (card_univ.trans (Fintype.card_prod _ _))
  have hs := sq_sum_le_card_mul_sum_sq (s:=G) (f:=total P B)
  have ha : ∑ r ∈ G, total P B r = ∑ r, total P B r := by
    apply sum_subset (subset_univ G)
    exact fun r hr hn => not_ne_iff.mp fun h => hn (mem_filter.mpr ⟨hr,h⟩)
  have hh := hs.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ G)))
  rw [ha,total_mass,total_square,Nat.cast_id] at hh
  by_contra! h
  have hm : Z*G.card ≤ (Z-T)*(Fintype.card F*Fintype.card F) := by
    rw [Nat.sub_mul]
    have ht := congrArg (Z*·) he
    rw [mul_add] at ht
    omega
  have h₁ := (Nat.mul_le_mul_left Z hh).trans_eq
    (show Z*(G.card*_) = Z*G.card*(P.card*((P.card-1)*B.card^2+Fintype.card F*B.card)) by
      rw [mul_assoc])
  have h₂ := h₁.trans (Nat.mul_le_mul_right _ hm)
  have h₃ := Nat.mul_lt_mul_of_pos_right hc
    (show 0 < (Fintype.card F*Fintype.card F)*(P.card*B.card) by positivity)
  exact h₃.not_ge (by convert h₂ using 1 <;> ring)

def missed (P : Finset F) (B : ℕ → ℕ → Finset F) (k : ℕ) (r : F × F) (a : ℕ) :=
  (range k).filter (fun i => total P (B a i) r = 0)

lemma aggregate {P : Finset F} (B : ℕ → ℕ → Finset F)
    (hk : 0 < k) (hJ : J.Nonempty)
    (hp : 0 < P.card) (hw : 0 < w) (hb : ∀ a ∈ J, ∀ i < k, (B a i).card = w)
    (hc : (J.card*k-T)*((P.card-1)*w+Fintype.card F) < J.card*k*(P.card*w)) :
    ∃ r, (∑ a ∈ J, (missed P B k r a).card) < T := by
  have he : (∑ r, ∑ a ∈ J, (missed P B k r a).card) =
       ∑ a ∈ J, ∑ i ∈ range k, (emptyMaps P (B a i)).card := by
    simp only [missed,emptyMaps,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  have hs : J.card*k * (∑ r, ∑ a ∈ J, (missed P B k r a).card) <
      J.card*k * ∑ _ : F × F, T := by
    rw [he,mul_sum]
    have h₁ : J.card*k * (∑ _ : F × F, T) =
        ∑ _ ∈ J, ∑ _ ∈ range k, T*(Fintype.card F*Fintype.card F) := by
      simp only [sum_const,smul_eq_mul,card_range,card_univ,Fintype.card_prod]
      ring
    rw [h₁]
    apply sum_lt_sum_of_nonempty hJ
    intro a ha
    rw [mul_sum]
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hk.ne')
    intro i hi
    exact miss_bound hp (by rwa [hb a ha i (mem_range.mp hi)])
      (by rwa [hb a ha i (mem_range.mp hi)])
  obtain ⟨r,_,hr⟩ := exists_lt_of_sum_lt (Nat.lt_of_mul_lt_mul_left hs)
  exact ⟨r,hr⟩

end

/-! Two coordinates in one cyclic group. The first identifies a Sidon
    label, and the other is translated independently within each row. -/

def code (m k : ℕ) (d : ℕ → ℕ) (a i : ℕ) := a + m*((i+d a)%k)

lemma decode {d : ℕ → ℕ} {a b c e i j u v : ℕ} (hm : 0 < m)
    (hs : Balanced J m d)
    (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J) (he : e ∈ J)
    (h : code m k d a i+code m k d b j ≡ code m k d c u+code m k d e v [MOD m*k]) :
    i+j ≡ u+v [MOD k] := by
  have h₁ : a+b ≡ c+e [MOD m] := by
    have ht := Nat.ModEq.of_dvd (dvd_mul_right m k) h
    unfold code Nat.ModEq at ht
    rw [Nat.add_mod,Nat.add_mod (c+_),Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at ht
    unfold Nat.ModEq
    rwa [Nat.add_mod,Nat.add_mod c]
  obtain ⟨ht,hd⟩ := hs a ha b hb c hc e he h₁
  unfold code at h
  rw [add_add_add_comm a,add_add_add_comm c,ht,← mul_add,← mul_add] at h
  have hg := Nat.ModEq.mul_left_cancel' hm.ne' (Nat.ModEq.add_left_cancel' _ h)
  have hh : i+d a+(j+d b) ≡ u+d c+(v+d e) [MOD k] := by
    unfold Nat.ModEq at *
    rwa [Nat.add_mod,Nat.add_mod (u+_)]
  rw [add_add_add_comm i,add_add_add_comm u,hd] at hh
  exact Nat.ModEq.add_right_cancel' _ hh

lemma from_cells {A : Finset ℕ} [Fact q.Prime] (r : ZMod q × ZMod q)
    (d : ℕ → ℕ) (hk : 0 < k) (hm : 0 < m) (hj : J ⊆ range m) (hs : Balanced J m d)
    (hq : 2*(m*k)*w ≤ q) (h : ∀ i < k, ∃ a ∈ J, ∃ x ∈ A,
      affine r (x : ZMod q) ∈ cell q (m*k) w (code m k d a i)) :
    ∃ f, Represents A k f := by
  have pick (i : ℕ) : ∃ a x : ℕ, i < k → a ∈ J ∧ x ∈ A ∧
      affine r (x : ZMod q) ∈ cell q (m*k) w (code m k d a i) := by
    by_cases hi : i < k
    · obtain ⟨a,ha,x,hx,hz⟩ := h i hi
      exact ⟨a,x,fun _ => ⟨ha,hx,hz⟩⟩
    exact ⟨0,0,fun h' => (hi h').elim⟩
  choose a f hf using pick
  let z (i : ℕ) := (affine r (f i)).val
  let t (i : ℕ) := code m k d (a i) i
  have hv (i) (hi : i < k) : z i < m*k*w ∧ z i%(m*k) = t i :=
    decode_cell hq (cell_range (mem_range.mp (hj (hf i hi).1)) (Nat.mod_lt _ hk))
      (hf i hi).2.2
  refine ⟨f,fun i hi => (hf i hi).2.1,?_⟩
  intro i hi j hj' u hu v hv' e
  have hh : ((z i+z j : ℕ) : ZMod q) = ((z u+z v : ℕ) : ZMod q) := by
    simp only [Nat.cast_add,z,ZMod.natCast_zmod_val,affine]
    have ht := congrArg (fun x : ℕ => (x : ZMod q)) e
    simp only [Nat.cast_add] at ht
    calc
      _ = r.1*((f i : ZMod q)+f j)+2*r.2 := by ring
      _ = r.1*((f u : ZMod q)+f v)+2*r.2 := by rw [ht]
      _ = _ := by ring
  have e₁ := hv i hi
  have e₂ := hv j hj'
  have e₃ := hv u hu
  have e₄ := hv v hv'
  rw [mul_assoc] at hq
  have hz : z i+z j=z u+z v := small_cast (by omega) (by omega) hh
  apply decode (d:=d) hm hs (hf i hi).1 (hf j hj').1 (hf u hu).1 (hf v hv').1
  have ht := congrArg (· % (m*k)) hz
  rwa [Nat.add_mod,Nat.add_mod (z u),e₁.2,e₂.2,e₃.2,e₄.2] at ht

lemma prime_error {Z N R : ℕ} (hZ : 0 < Z) (hn : 0 < N) (hr : 0 < R)
    (hh : (Z-T)*(R-1) < T*N) (hw : Z*R < w) (hq : q < R*w+R) :
    (Z-T)*((N-1)*w+q) < Z*(N*w) := by
  have hz := Nat.mul_le_mul_right R (Nat.sub_le Z T)
  have h := Nat.mul_le_mul_left (Z-T) hq.le
  have h₁ := Nat.mul_le_mul_right w (show (Z-T)*(R-1)+1 ≤ T*N from hh)
  by_cases ht : T ≤ Z
  · have h₂ := congrArg (· * (N*w)) (Nat.sub_add_cancel ht)
    have h₃ := congrArg (· * ((Z-T)*w)) (Nat.sub_add_cancel hn)
    have h₄ := congrArg (· * ((Z-T)*w)) (Nat.sub_add_cancel hr)
    nlinarith only [hz,h,h₁,h₂,h₃,h₄,hw]
  rw [Nat.sub_eq_zero_of_le (lt_of_not_ge ht).le,zero_mul]
  exact Nat.mul_pos (by omega) (Nat.mul_pos hn (by omega))

/-- A template supplies compatible row translations. -/
theorem from_template {A : Finset ℕ} (hk : 0 < k) (hm : 0 < m)
    (hs : Template J m)
    (ht : k*(T-1)^J.card < (J.card*k)^J.card)
    (hn : (J.card*k-T)*(2*(m*k)-1) < T*A.card) :
    ∃ f, Represents A k f := by
  have hJ := hs.1
  have hj := hs.2.1
  let R := 2*(m*k)
  let Z := J.card*k
  have hr : 0 < R := by unfold R;positivity
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes
    (A.sup id + 1 + R*(Z*R+1))
  let _ : Fact q.Prime := ⟨hp⟩
  let w := q / R
  have hw : Z*R+1 ≤ w := (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm];omega)
  have hl : 2*(m*k)*w ≤ q := Nat.mul_div_le q R
  have hu : q < R*w+R := by
    have hh := Nat.mod_add_div q R
    have := Nat.mod_lt q hr
    unfold w
    omega
  have hA (x) (hx : x ∈ A) : x < q := by
    have : x ≤ A.sup id := le_sup (f:=id) hx
    omega
  let P := A.image (fun x : ℕ => (x : ZMod q))
  have hc : P.card = A.card := card_image_iff.mpr fun x hx y hy =>
    small_cast (hA x hx) (hA y hy)
  have hN : 0 < A.card := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
  let B (a i : ℕ) := cell q (m*k) w (a+m*i)
  have hb (a) (ha : a ∈ J) (i) (hi : i < k) : (B a i).card = w :=
    cell_size hl (cell_range (mem_range.mp (hj ha)) hi)
  obtain ⟨r,fr⟩ := aggregate (P:=P) (T:=T) B hk hJ
    (by rwa [hc]) (by omega : 0 < w) hb
    (by rw [hc,ZMod.card];exact prime_error (Nat.mul_pos (card_pos.mpr hJ) hk) hN hr hn hw hu)
  obtain ⟨d,hb',hd⟩ := complete hk hs _ fr ht
  apply from_cells r d hk hm hj hb' hl
  intro i hi
  obtain ⟨a,ha,h⟩ := hd i hi
  refine ⟨a,ha,?_⟩
  by_contra! he
  apply h
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hk),sum_eq_zero ?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ite_eq_right (he x hx)

theorem from_sidon {A : Finset ℕ} (hk : 0 < k) (hm : 0 < m)
    (hJ : J.Nonempty) (hj : J ⊆ range m) (hs : CyclicSidon J m)
    (ht : k*(T-1)^J.card < (J.card*k)^J.card)
    (hn : (J.card*k-T)*(2*(m*k)-1) < T*A.card) :
    ∃ f, Represents A k f :=
  from_template hk hm (sidon_template hJ hj hs) ht hn

/-- Finite specialization with two rows. -/
theorem two_rows {A : Finset ℕ} (hk : 0 < k)
    (ht : k*(T-1)^2 < (2*k)^2) (hn : (2*k-T)*(6*k-1) < T*A.card) :
    ∃ f, Represents A k f := by
  have hs : CyclicSidon {0,1} 3 := by unfold CyclicSidon; decide
  have hc : ({0,1} : Finset ℕ).card = 2 := by decide
  apply from_sidon (J:={0,1}) (T:=T) hk (by decide : 0 < 3) (by decide) (by decide) hs
  · rwa [hc]
  rwa [hc,← mul_assoc]

/-- Finite specialization with three rows. -/
theorem three_rows {A : Finset ℕ} (hk : 0 < k)
    (ht : k*(T-1)^3 < (3*k)^3) (hn : (3*k-T)*(14*k-1) < T*A.card) :
    ∃ f, Represents A k f := by
  have hs : CyclicSidon {0,1,3} 7 := by unfold CyclicSidon; decide
  have hc : ({0,1,3} : Finset ℕ).card = 3 := by decide
  apply from_sidon (J:={0,1,3}) (T:=T) hk (by decide : 0 < 7) (by decide) (by decide) hs
  · rwa [hc]
  rwa [hc,← mul_assoc]

theorem density {A : Finset ℕ} {g : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hs : Template J m)
    (ht : k < g^J.card) (hn : (g-1)*(2*(m*k)-1) < A.card) :
    ∃ f, Represents A k f := by
  have hJ := hs.1
  have hg : 0 < g := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_pow (card_pos.mpr hJ).ne'] at ht
    omega
  let Z := J.card*k
  let T := Z/g+1
  have hz : 0 < Z := Nat.mul_pos (card_pos.mpr hJ) hk
  have h₁ : g*(T-1) ≤ Z := by unfold T;simp only [Nat.add_sub_cancel,Nat.mul_div_le]
  have h₂ : Z < T*g := (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_self _)
  apply from_template (T:=T) hk hm hs
  · apply Nat.lt_of_mul_lt_mul_left (a:=g^J.card)
    have hp := Nat.pow_le_pow_left h₁ J.card
    rw [Nat.mul_pow] at hp
    change g^J.card * (k*(T-1)^J.card) < g^J.card * Z^J.card
    nlinarith only [Nat.mul_le_mul_left k hp,
      Nat.mul_lt_mul_of_pos_right ht (show 0 < Z^J.card by positivity)]
  have h₃ : J.card*k-T ≤ T*(g-1) := by
    rw [Nat.mul_sub,mul_one]
    exact Nat.sub_le_sub_right h₂.le _
  exact (Nat.mul_le_mul_right _ h₃).trans_lt
    (by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hn (Nat.succ_pos _))

theorem prime_rows {A : Finset ℕ} {g p : ℕ} (hk : 0 < k) (hp : Nat.Prime p)
    (ht : k < g^(p-1)) (hn : (g-1)*(2*(p*(p-1)*k)-1) < A.card) :
    ∃ f, Represents A k f := by
  obtain ⟨J,hj,hc,hs⟩ := ruzsa _ hp
  exact density (g:=g) hk (Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt))
    (sidon_template (card_pos.mp (hc.symm ▸ Nat.sub_pos_of_lt hp.one_lt)) hj hs) (by rwa [hc]) hn

/-- A completely explicit form with base five.
    Taking t to be the number of base-five digits yields O(k log² k). -/
theorem logarithmic {A : Finset ℕ} {t : ℕ} (hk : 0 < k)
    (ht : k < 5^t) (hn : 32*t*t*k ≤ A.card) :
    ∃ f, Represents A k f := by
  have ht' : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at ht
    omega
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul t ht'.ne'
  apply prime_rows (g:=5) hk hp
  · exact ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h : p*(p-1)*k ≤ (2*t)*(2*t)*k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hu ((Nat.sub_le _ _).trans hu))
  have h₁ : 0 < p*(p-1)*k := Nat.mul_pos (Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)) hk
  have h₂ : 2*(p*(p-1)*k)-1 < 2*(p*(p-1)*k) := by omega
  nlinarith only [h,hn,h₂]

theorem two_at_31 {A : Finset ℕ} (hn : 771 ≤ A.card) :
    ∃ f, Represents A 31 f :=
  two_rows (T:=12) (by decide) (by decide) (by omega)

/-! One shared shift can serve many pairs of rows. Apply the geometric
    mean bound in the shift variable before multiplying over the rows. -/

lemma common_shift (hk : 0 < k) (J : Finset ℕ) (U V : ℕ → Finset ℕ) :
    ∃ z, k^J.card * (∏ a ∈ J, (skipped (U a) (V a) k z).card) ≤
      ∏ a ∈ J, (U a).card*(V a).card := by
  let H (z : ℕ) := ∏ a ∈ J, k*(skipped (U a) (V a) k z).card
  obtain ⟨z,_,hz⟩ := exists_min_image (range k) H (nonempty_range_iff.mpr hk.ne')
  have hs : (∏ y ∈ range k, H y) ≤ (∏ a ∈ J, (U a).card*(V a).card)^k := by
    unfold H
    rw [prod_comm,← prod_pow]
    apply prod_le_prod
    intro a _
    rw [prod_mul_distrib,prod_const]
    have h := (mean_product (range k)
      (fun y => (skipped (U a) (V a) k y).card)).trans
      (Nat.pow_le_pow_left (shift_sum k (U a) (V a)) _)
    simpa only [card_range] using h
  have hl := (prod_le_prod (s:=range k) (fun i hi => hz i hi)).trans hs
  rw [prod_const,card_range] at hl
  have h := (Nat.pow_le_pow_iff_left hk.ne').mp hl
  unfold H at h
  rw [prod_mul_distrib,prod_const] at h
  exact ⟨z,h⟩

def doubleRows (J : Finset ℕ) :=
  (J.image (fun a => 3*a)) ∪ (J.image (fun a => 3*a+1))

lemma separate (J : Finset ℕ) :
    Disjoint (J.image (fun a => 3*a)) (J.image (fun a => 3*a+1)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,he⟩ := mem_image.mp hy
  omega

lemma double_card (J : Finset ℕ) : (doubleRows J).card = J.card+J.card := by
  rw [doubleRows,card_union_of_disjoint (separate J),
    card_image_of_injective _ (show Function.Injective (fun a : ℕ => 3*a) by
      intro a b e;dsimp at e;omega),
    card_image_of_injective _ (show Function.Injective (fun a : ℕ => 3*a+1) by
      intro a b e;dsimp at e;omega)]

lemma double_product (J : Finset ℕ) (f : ℕ → ℕ) :
    (∏ x ∈ doubleRows J, f x) = ∏ a ∈ J, f (3*a)*f (3*a+1) := by
  rw [doubleRows,prod_union (separate J),prod_mul_distrib,prod_image,prod_image]
  all_goals intro a _ b _ e;dsimp at e;omega

lemma double_mem {x : ℕ} (hx : x ∈ doubleRows J) :
    ∃ a ∈ J, ∃ b ≤ 1, x=3*a+b := by
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ⟨a,ha,0,by decide,rfl⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact ⟨a,ha,1,le_refl _,rfl⟩

def extend (d : ℕ → ℕ) (z x : ℕ) := d (x/3)+(x%3)*z

lemma extend_digit (d : ℕ → ℕ) (z a b : ℕ) (hb : b ≤ 1) :
    extend d z (3*a+b) = d a+b*z := by
  unfold extend
  rw [show (3*a+b)/3 = a by omega,show (3*a+b)%3=b by omega]

lemma double_balanced {d : ℕ → ℕ} (hd : Balanced J m d) (z : ℕ) :
    Balanced (doubleRows J) (3*m) (extend d z) := by
  intro x hx y hy u hu v hv he
  obtain ⟨a,ha,i,hi,rfl⟩ := double_mem hx
  obtain ⟨b,hb,j,hj,rfl⟩ := double_mem hy
  obtain ⟨c,hc,r,hr,rfl⟩ := double_mem hu
  obtain ⟨e,he',s,hs,rfl⟩ := double_mem hv
  rw [add_add_add_comm (3*a),add_add_add_comm (3*c),← mul_add,← mul_add] at he
  have h : i+j=r+s := by
    have hh := Nat.ModEq.of_dvd (dvd_mul_right 3 m) he
    unfold Nat.ModEq at hh
    rw [add_comm (3*_),add_comm (3*(c+e)),Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show i+j < 3 by omega),
      Nat.mod_eq_of_lt (show r+s < 3 by omega)] at hh
    exact hh
  rw [h] at he
  have h₁ := Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
    (Nat.ModEq.add_right_cancel' _ he)
  obtain ⟨h₂,h₃⟩ := hd a ha b hb c hc e he' h₁
  refine ⟨by omega,?_⟩
  rw [extend_digit _ _ _ _ hi,extend_digit _ _ _ _ hj,extend_digit _ _ _ _ hr,
    extend_digit _ _ _ _ hs,add_add_add_comm (d a),add_add_add_comm (d c),
    ← add_mul,← add_mul,h,h₃]

lemma double_template (h : Template J m) : Template (doubleRows J) (3*m) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := h.1
    exact ⟨3*a,mem_union_left _ (mem_image_of_mem _ ha)⟩
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := double_mem hx
    have := mem_range.mp (h.2.1 ha)
    exact mem_range.mpr (by omega)
  intro k hk E he
  rw [double_card,pow_add,double_product] at he
  obtain ⟨z,hz⟩ := common_shift hk J (fun a => E (3*a)) (fun a => E (3*a+1))
  let F a := skipped (E (3*a)) (E (3*a+1)) k z
  have hf : k*(∏ a ∈ J, (F a).card) < k^J.card := by
    apply Nat.lt_of_mul_lt_mul_left (a:=k^J.card)
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left k hz).trans_lt he
  obtain ⟨d,hd,hf'⟩ := h.2.2 k hk F hf
  refine ⟨extend d z,double_balanced hd z,?_⟩
  intro i hi
  obtain ⟨a,ha,hm⟩ := hf' i hi
  by_cases hl : (i+d a)%k ∈ E (3*a)
  · refine ⟨3*a+1,mem_union_right _ (mem_image_of_mem _ ha),?_⟩
    intro hu
    apply hm
    refine mem_filter.mpr ⟨hl,?_⟩
    rw [extend_digit _ _ _ _ (by decide : 1 ≤ 1),one_mul,← add_assoc] at hu
    rwa [Nat.mod_add_mod]
  refine ⟨3*a,mem_union_left _ (mem_image_of_mem _ ha),?_⟩
  have hh : extend d z (3*a)=d a := by
    simpa using extend_digit d z a 0 (by decide)
  rwa [hh]

def cube : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => doubleRows (cube n)

lemma cube_card (n : ℕ) : (cube n).card = 2^n := by
  induction n with
  | zero => simp [cube]
  | succ n ih => rw [cube,double_card,ih,pow_succ,mul_two]

lemma cube_template (n : ℕ) : Template (cube n) (3^n) := by
  induction n with
  | zero =>
    rw [cube,pow_zero]
    exact sidon_template (by decide) (by decide) (by unfold CyclicSidon;decide)
  | succ n ih => rw [cube,pow_succ']; exact double_template ih

theorem binary_rows {A : Finset ℕ} {n : ℕ} (hk : 0 < k)
    (ht : k*(T-1)^(2^n) < (2^n*k)^(2^n))
    (hn : (2^n*k-T)*(2*(3^n*k)-1) < T*A.card) :
    ∃ f, Represents A k f := by
  apply from_template (T:=T) hk (by positivity : 0 < 3^n) (cube_template n)
  · rwa [cube_card]
  rwa [cube_card]

/-- If k < g^(2^n), then 2 (g−1) k 3^n elements suffice. -/
theorem binary_bound {A : Finset ℕ} {g n : ℕ} (hk : 0 < k)
    (ht : k < g^(2^n)) (hn : (g-1)*(2*(3^n*k)-1) < A.card) :
    ∃ f, Represents A k f :=
  density (g:=g) hk (by positivity) (cube_template n) (by rwa [cube_card]) hn

theorem at_31 {A : Finset ℕ} (hn : 747 ≤ A.card) :
    ∃ f, Represents A 31 f :=
  binary_rows (n:=2) (T:=53) (by decide) (by decide) (by omega)

end CyclicRepresentatives
