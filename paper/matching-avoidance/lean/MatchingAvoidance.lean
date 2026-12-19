module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

/-! A finite bound on missing all edges of a matching under eight-wise independence.
    The coordinates are indexed by pairs (edge, endpoint). -/

@[expose] public section

open Finset
noncomputable section
namespace MatchingAvoidance

def sign (v : Bool) : ℝ := if v then 1 else -1

variable {I Ω : Type}

def chi (S : Finset I) (z : I → Bool) : ℝ := ∏ i ∈ S, sign (z i)

def avg [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ a, w a * f a

/-- Vanishing of every nonconstant Walsh character on at most eight bits. -/
def Eight [Fintype Ω] (w : Ω → ℝ) (z : Ω → I → Bool) : Prop :=
  ∀ S : Finset I, S.Nonempty → S.card ≤ 8 → avg w (fun a => chi S (z a)) = 0

private inductive Low (I : Type) (d : ℕ) : ((I → Bool) → ℝ) → Prop
  | basis (S : Finset I) (hs : S.card ≤ d) : Low I d (chi S)
  | add {f g} : Low I d f → Low I d g → Low I d (fun z => f z + g z)
  | scale (c : ℝ) {f} : Low I d f → Low I d (fun z => c * f z)

variable {d e : ℕ} {f g : (I → Bool) → ℝ}

private lemma Low.constant (c : ℝ) : Low I d (fun _ => c) := by
  simpa [chi] using Low.scale c (Low.basis (I := I) (d := d) ∅ (by simp))

private lemma Low.coord (i : I) : Low I 1 (fun z => sign (z i)) := by
  rw [show (fun z : I → Bool => sign (z i)) = chi {i} by funext z; simp [chi]]
  exact Low.basis {i} (by simp)

private lemma prod_cancel (S T : Finset I) (z : I → Bool) [DecidableEq I] :
    chi S z * chi T z = chi ((S \ T) ∪ (T \ S)) z := by
  have hd : Disjoint (S \ T) (T \ S) :=
    disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hh : chi (S ∩ T) z * chi (S ∩ T) z = 1 := by
    rw [chi, ← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    cases h : z i <;> simp [sign]
  have h₁ : chi (S ∩ T) z * chi (S \ T) z = chi S z :=
    prod_inter_mul_prod_sdiff S T _
  have h₂ : chi (S ∩ T) z * chi (T \ S) z = chi T z := by
    rw [inter_comm]
    exact prod_inter_mul_prod_sdiff T S _
  rw [← h₁,← h₂,mul_mul_mul_comm,hh,one_mul,chi,chi,chi,prod_union hd]

private lemma Low.mul (hf : Low I d f) (hg : Low I e g) :
    Low I (d+e) (fun z => f z * g z) := by
  classical
  induction hf with
  | add _ _ h₁ h₂ => simpa only [add_mul] using Low.add h₁ h₂
  | scale c _ h => simpa only [mul_assoc] using Low.scale c h
  | basis S hs =>
    induction hg with
    | add _ _ h₁ h₂ => simpa only [mul_add] using Low.add h₁ h₂
    | scale c _ h => simpa only [mul_left_comm (chi S _) c] using Low.scale c h
    | basis T ht =>
      simp_rw [prod_cancel]
      exact Low.basis _ ((card_union_le _ _).trans
        (Nat.add_le_add ((card_le_card sdiff_subset).trans hs)
          ((card_le_card sdiff_subset).trans ht)))

private lemma Low.sq (hf : Low I d f) : Low I (d+d) (fun z => (f z)^2) := by
  simpa only [pow_two] using hf.mul hf

private lemma Low.sum {J : Type} (s : Finset J) (F : J → (I → Bool) → ℝ)
    (h : ∀ i, Low I d (F i)) : Low I d (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Low.constant (I:=I) (d:=d) 0)
  | @insert i s hi ih => simpa only [sum_insert hi] using Low.add (h i) ih

variable [Fintype Ω] {w : Ω → ℝ} {z : Ω → I → Bool}

private lemma resample [DecidableEq I] (he : Eight w z) (i : I) (hf : Low I 8 f) :
    2 * avg w (fun a => f (z a)) =
      avg w (fun a => f (Function.update (z a) i false)) +
      avg w (fun a => f (Function.update (z a) i true)) := by
  induction hf with
  | basis S hs =>
    by_cases hi : i ∈ S
    · rw [he S ⟨i,hi⟩ hs, mul_zero, avg, avg, ← sum_add_distrib]
      symm
      apply sum_eq_zero
      intro a _
      have hv (b : Bool) :
          chi S (Function.update (z a) i b) = sign b * chi (S.erase i) (z a) := by
        rw [chi, ← mul_prod_erase _ _ hi, Function.update_self]
        congr 1
        exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
      rw [hv,hv]
      simp [sign]
    · have hv (a : Ω) (b : Bool) : chi S (Function.update (z a) i b) = chi S (z a) := by
        exact prod_congr rfl fun j hj => by
          have h : j ≠ i := fun e => hi (e ▸ hj)
          rw [Function.update_of_ne h]
      simp_rw [hv]
      exact two_mul _
  | add _ _ h₁ h₂ =>
    simp only [avg,mul_add,sum_add_distrib] at *
    linarith only [h₁,h₂]
  | scale c _ h =>
    simp only [avg, mul_left_comm (w _) c, ← mul_sum] at *
    rw [mul_left_comm 2 c, h, mul_add]



variable {J : Type}

def X (s : Finset J) (u : J × Bool → Bool) : ℝ :=
  ∑ i ∈ s, (sign (u (i,false)) + sign (u (i,true)))

def A (s : Finset J) (u : J × Bool → Bool) : ℝ :=
  ∑ i ∈ s, (-1) * (sign (u (i,false)) * sign (u (i,true)))

def score (r b x a : ℝ) : ℝ := ((a + b * (x^2 - 2*r))^2 - r)^2

private lemma score_low (s : Finset J) (x a b r : ℝ) :
    Low (J × Bool) 8 (fun u => score r b (x+X s u) (a+A s u)) := by
  have hx : Low (J × Bool) 1 (fun u => x + X s u) :=
    Low.add (Low.constant x) (Low.sum s _ fun i =>
      Low.add (Low.coord (i,false)) (Low.coord (i,true)))
  have ha : Low (J × Bool) 2 (fun u => a + A s u) :=
    Low.add (Low.constant a) (Low.sum s _ fun i =>
      Low.scale (-1) ((Low.coord (i,false)).mul (Low.coord (i,true))))
  unfold score
  simp only [sub_eq_add_neg]
  exact Low.sq (Low.add (Low.sq (Low.add ha
    (Low.scale b (Low.add hx.sq (Low.constant (-(2*r))))))) (Low.constant (-r)))

private lemma Low.fix [DecidableEq I] (i : I) (b : Bool) (hf : Low I d f) :
    Low I d (fun u => f (Function.update u i b)) := by
  induction hf with
  | add _ _ h₁ h₂ => exact Low.add h₁ h₂
  | scale c _ h => exact Low.scale c h
  | basis S hs =>
    by_cases hi : i ∈ S
    · have hv (u : I → Bool) :
          chi S (Function.update u i b) = sign b * chi (S.erase i) u := by
        rw [chi, ← mul_prod_erase _ _ hi, Function.update_self]
        congr 1
        exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
      simp_rw [hv]
      exact Low.scale _ (Low.basis _ ((card_le_card (erase_subset i S)).trans hs))
    · have hv (u : I → Bool) : chi S (Function.update u i b) = chi S u := by
        exact prod_congr rfl fun j hj => by
          have h : j ≠ i := fun e => hi (e ▸ hj)
          rw [Function.update_of_ne h]
      simp_rw [hv]
      exact Low.basis _ hs

variable {u : Ω → J × Bool → Bool}

def shift (w : Ω → ℝ) (u : Ω → J × Bool → Bool) (s : Finset J)
    (r b x a : ℝ) : ℝ := avg w (fun j => score r b (x + X s (u j)) (a + A s (u j)))

private lemma step [DecidableEq J] (he : Eight w u) (s : Finset J) (i : J)
    (hi : i ∉ s) (r b x a : ℝ) :
    4 * shift w u (insert i s) r b x a =
        shift w u s r b (x-2) (a-1) + shift w u s r b (x+2) (a-1)
          + 2 * shift w u s r b x (a+1) := by
  let f := fun z => score r b (x + X (insert i s) z) (a + A (insert i s) z)
  have h : Low (J × Bool) 8 f := score_low _ _ _ _ _
  let modif := fun (z : J × Bool → Bool) (c d : Bool) =>
    Function.update (Function.update z (i,true) d) (i,false) c
  have hh (c d : Bool) :
      avg w (fun j => f (modif (u j) c d)) =
        shift w u s r b (x + (sign c + sign d)) (a - sign c * sign d) := by
    unfold shift
    congr 1
    funext j
    have hv (k : J) (hk : k ∈ s) (e : Bool) : modif (u j) c d (k,e) = u j (k,e) := by
      have hv : k ≠ i := fun h => hi (h ▸ hk)
      simp [modif,Function.update,hv]
    have hx : X s (modif (u j) c d) = X s (u j) :=
      sum_congr rfl fun k hk => by rw [hv k hk, hv k hk]
    have ha : A s (modif (u j) c d) = A s (u j) :=
      sum_congr rfl fun k hk => by rw [hv k hk, hv k hk]
    have hxx : X (insert i s) (modif (u j) c d) = sign c + sign d + X s (u j) := by
      rw [X, sum_insert hi, ← hx]
      simp [modif,X]
    have haa : A (insert i s) (modif (u j) c d) = -(sign c * sign d) + A s (u j) := by
      rw [A, sum_insert hi, ← ha]
      simp [modif,A]
    unfold f
    rw [hxx,haa,← add_assoc,← add_assoc a,sub_eq_add_neg]
  have h₁ := resample he (i,false) h
  have h₂ (c : Bool) := resample he (i,true) (Low.fix (i,false) c h)
  have h₃ (c : Bool) : 2 * avg w (fun j => f (Function.update (u j) (i,false) c)) =
      shift w u s r b (x + (sign c + sign false)) (a - sign c * sign false) +
      shift w u s r b (x + (sign c + sign true)) (a - sign c * sign true) :=
    (h₂ c).trans (congrArg₂ (· + ·) (hh c false) (hh c true))
  have h₄ := h₃ false
  have h₅ := h₃ true
  norm_num [sign,show ∀ a : ℝ, a - (-1) = a+1 by intro a;ring, sub_eq_add_neg] at h₄ h₅ ⊢
  change 4 * avg w (fun j => f (u j)) = _
  linarith only [h₁,h₄,h₅]

/- The averaging operator on shifted scores has fourth finite differences
   independent of the starting point. We exhibit and check all four. -/

private def d0 (r b x a : ℝ) : ℝ := ((a+b*x^2)^2-r)^2

private def d1 (r b x a : ℝ) : ℝ :=
  6*a^2 + 1 - 2*r
    + b * (8*(a-1)^3 + 12*a*x^2 - 8*(a-1)*r)
    + b^2 * ((48 + 72*x^2)*(a-1)^2 + 6*x^4 - (16+24*x^2)*r)
    + b^3 * (128+480*x^2+120*x^4)*(a-1)
    + b^4 * (128+896*x^2+560*x^4+56*x^6)

private def d2 (r b x a : ℝ) : ℝ :=
  6 + 48*(a-1)*b + (144*a^2-576*a+672+144*x^2-48*r)*b^2
    + (1920+1440*x^2)*(a-2)*b^3 + (8064+13440*x^2+1680*x^4)*b^4

private def d3 (_r b x a : ℝ) : ℝ :=
  432*b^2 + 2880*(a-3)*b^3 + (40320+20160*x^2)*b^4

private def d4 (_r b _x _a : ℝ) : ℝ := 40320*b^4

private def diff (f : ℝ → ℝ → ℝ) (x a : ℝ) : ℝ :=
  (f (x-2) (a-1) + f (x+2) (a-1) + 2 * f x (a+1))/4 - f x a

set_option maxHeartbeats 1600000 in
private lemma diffs (r b x a : ℝ) :
    diff (d0 r b) x a = d1 r b x a ∧ diff (d1 r b) x a = d2 r b x a ∧
    diff (d2 r b) x a = d3 r b x a ∧ diff (d3 r b) x a = d4 r b x a ∧
    diff (d4 r b) x a = 0 := by
  unfold diff d0 d1 d2 d3 d4
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

private def walk (n r b x a : ℝ) : ℝ :=
  d0 r b x a + n*d1 r b x a + n*(n-1)/2*d2 r b x a +
    n*(n-1)*(n-2)/6*d3 r b x a + n*(n-1)*(n-2)*(n-3)/24*d4 r b x a

set_option maxHeartbeats 1600000 in
private lemma walk_step (n r b x a : ℝ) :
    walk n r b (x-2) (a-1) + walk n r b (x+2) (a-1) + 2 * walk n r b x (a+1) =
      4 * walk (n+1) r b x a := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := diffs r b x a
  unfold diff at *
  unfold walk
  linear_combination 4 * h₀ + 4*n*h₁ + 2*n*(n-1)*h₂ +
    (2/3)*n*(n-1)*(n-2)*h₃ + (1/6)*n*(n-1)*(n-2)*(n-3)*h₄

private lemma compute_shift (he : Eight w u) (hn : ∑ j, w j = 1) (s : Finset J) (r b x a : ℝ) :
    shift w u s r b x a = walk s.card r b x (a-2*b*r) := by
  classical
  induction s using Finset.induction_on generalizing x a with
  | empty =>
    simp [shift,X,A,avg,← sum_mul,hn,score,walk,d0]
    ring
  | @insert i s hi ih =>
    have h := step he s i hi r b x a
    rw [ih,ih,ih,show a - 1 - 2*b*r = a - 2*b*r - 1 by ring,
      show a + 1 - 2*b*r = a - 2*b*r + 1 by ring,walk_step] at h
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith only [h]

def cost (r b : ℝ) : ℝ :=
  2*r*(r-1) - 16*r*(r-1)*b + (32*r^3+128*r^2-144*r)*b^2 +
    (-960*r^3+2016*r^2-1088*r)*b^3 + (960*r^4-2496*r^3+2096*r^2-544*r)*b^4

set_option maxHeartbeats 800000 in
theorem score_average (he : Eight w u) (hn : ∑ j, w j = 1) (s : Finset J) (b : ℝ) :
    avg w (fun j => score s.card b (X s (u j)) (A s (u j))) = cost s.card b := by
  have h := compute_shift he hn s (s.card:ℝ) b 0 0
  simp only [shift,zero_add] at h
  rw [h]
  unfold walk d0 d1 d2 d3 d4 cost
  ring

/-- The chosen endpoints do not contain a whole edge. -/
def Miss (s : Finset J) (z : J × Bool → Bool) : Prop :=
  ∀ i ∈ s, ¬ (z (i, false) = true ∧ z (i, true) = true)

private lemma contact {s : Finset J} {z : J × Bool → Bool} (hz : Miss s z) :
    A s z = (s.card : ℝ) + X s z := by
  have h : A s z = ∑ i ∈ s, (1 + (sign (z (i,false)) + sign (z (i,true)))) := by
    apply sum_congr rfl
    intro i hi
    have hv := hz i hi
    cases h : z (i,false) <;> cases h' : z (i,true) <;> simp [h,h',sign] at hv ⊢
  simpa [sum_add_distrib,X] using h

def level (r b : ℝ) := r - 2*b*r - 1/(4*b)

private lemma score_min {r b : ℝ} (hb : 0 < b) (hl : 0 ≤ level r b) (hh : r ≤ (level r b)^2)
    (x : ℝ) : ((level r b)^2-r)^2 ≤ score r b x (r+x) := by
  have h : level r b ≤ r+x+b*(x^2-2*r) := by
    rw [level,sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 4*b)]
    nlinarith only [sq_nonneg (1+2*b*x)]
  unfold score
  exact pow_le_pow_left₀ (sub_nonneg.mpr hh)
    (sub_le_sub (pow_le_pow_left₀ hl h 2) le_rfl) 2

open scoped Classical in
/-- Single-parameter eight-wise matching estimate, for any distribution
    on a finite sample space and any finite set of edges. -/
theorem avoidance (he : Eight w u) (hn : ∑ j, w j = 1) (hw : ∀ j, 0 ≤ w j)
    (s : Finset J) (b : ℝ) (hb : 0 < b) (hl : 0 ≤ level s.card b)
    (hh : (s.card:ℝ) < (level s.card b)^2) :
    (∑ j ∈ univ.filter (fun j => Miss s (u j)), w j) ≤
      cost s.card b / ((level s.card b)^2-s.card)^2 := by
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr hh) 2),sum_mul,← score_average he hn s b]
  unfold avg
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun j => Miss s (u j)) univ)
    (fun j _ _ => mul_nonneg (hw j) (show 0 ≤ score s.card b (X s (u j)) (A s (u j)) from sq_nonneg _)))
  apply sum_le_sum
  intro j hj
  have h := contact (mem_filter.mp hj).2
  rw [h]
  exact mul_le_mul_of_nonneg_left (score_min hb hl hh.le _) (hw j)

private lemma floor_level {t : ℝ} (ht : 8 ≤ t) :
    0 ≤ level (t^3) (1/(3*t^2)) ∧ t^3 < level (t^3) (1/(3*t^2)) ^ 2 := by
  have hp : 0 < t := by linarith
  have eq : level (t^3) (1/(3*t^2)) = t^3 - 2*t/3 - 3*t^2/4 := by
    unfold level
    field_simp
  rw [eq]
  obtain ⟨d,hd,rfl⟩ : ∃ d : ℝ, 0 ≤ d ∧ t = 8 + d := ⟨t-8, by linarith, by ring⟩
  constructor
  · ring_nf
    positivity
  · rw [← sub_pos]
    ring_nf
    positivity

set_option maxHeartbeats 1500000 in
private lemma floor_cost {t : ℝ} (ht : 8 ≤ t) :
    cost (t^3) (1/(3*t^2)) * (t^3)^2 ≤
      4 * ((level (t^3) (1/(3*t^2)))^2 - t^3)^2 := by
  have hp : 0 < t := by linarith
  unfold level cost
  field_simp
  rw [← sub_nonneg]
  obtain ⟨d,hd,rfl⟩ : ∃ d : ℝ, 0 ≤ d ∧ t = 8 + d := ⟨t-8, by linarith, by ring⟩
  ring_nf
  positivity

open scoped Classical in
theorem four_bound (he : Eight w u) (hn : ∑ j, w j = 1) (hw : ∀ j, 0 ≤ w j)
    (s : Finset J) (hs : 512 ≤ s.card) :
    (∑ j ∈ univ.filter (fun j => Miss s (u j)), w j) ≤ 4 / (s.card:ℝ)^2 := by
  have hn' : 0 ≤ (s.card:ℝ) := Nat.cast_nonneg _
  let t := (s.card:ℝ) ^ (((3 : ℕ):ℝ)⁻¹)
  have heq : t ^ 3 = (s.card:ℝ) := Real.rpow_inv_natCast_pow hn' (by decide)
  have ht : 8 ≤ t := by
    have ht' : 0 ≤ t := Real.rpow_nonneg hn' _
    by_contra! h
    have h' := pow_lt_pow_left₀ h ht' (by decide : 3 ≠ 0)
    rw [heq] at h'
    have h₅ : (512:ℝ) ≤ s.card := by exact_mod_cast hs
    norm_num at h'
    linarith
  have hp : 0 < t := by linarith
  have fl := floor_level ht
  have fc := floor_cost ht
  rw [heq] at fl fc
  have hr : 0 < (s.card:ℝ) := heq ▸ pow_pos hp 3
  exact (avoidance he hn hw s (1/(3*t^2)) (by positivity) fl.1 fl.2).trans
    ((div_le_div_iff₀ (pow_pos (sub_pos.mpr fl.2) 2) (pow_pos hr 2)).mpr fc)

end MatchingAvoidance
