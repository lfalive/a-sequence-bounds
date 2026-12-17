module

public import Mathlib

/-!
# An A-sequence with reciprocal sum exceeding 2.0661062616

The question on page 755 of S. C. Yang (2009) asks for a reciprocal sum
above 2.066. The compact witness in `witness326` and its completion
`compact_answer` use spacing 46515. The larger construction uses
spacing 52566 and gives `erdos_partial`, a lower bound for the supremum
in Erdős problem 876. Its first 428 terms also answer Yang's question.

The two main combinatorial lemmas are `add_rows` and `lift_gaps`.
All numerical certificates are checked by reduction in the kernel.
-/

@[expose] public section

open Finset

namespace ReciprocalBlocks

/-- No element is a subset sum of strictly smaller elements. -/
def Free (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ T : Finset ℕ, T ⊆ A → (∀ y ∈ T, y < x) → ∑ y ∈ T, y ≠ x

/-- Positive offset differences avoid all subset sums of the old set. -/
def Gaps (A L : Finset ℕ) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, y < x → ∀ U : Finset ℕ, U ⊆ A → (∑ z ∈ U, z) + y ≠ x

def spanRows (D b m : ℕ) (L : Finset ℕ) : Finset ℕ :=
  (range m ×ˢ L).image fun p => D * (p.1+1) + (b+p.2)

def Dom (D b : ℕ) (L : Finset ℕ) : Prop :=
  (∀ z ∈ L, z < b ∧ b+z < D) ∧ 0 < b

/-- Bound the residue sum when the sum of the row numbers is below `m`. -/
def Budget (D m C : ℕ) (F : Finset ℕ) : Prop :=
  ∀ V : Finset ℕ, V ⊆ F → (∑ y ∈ V, y / D) < m → (∑ y ∈ V, y % D) ≤ C

variable {A L : Finset ℕ} {D b m C : ℕ}

lemma split_set {B T : Finset ℕ} (ht : T ⊆ A ∪ B) :
    ∃ U V : Finset ℕ, U ⊆ A ∧ V ⊆ B ∧ V ⊆ T ∧ (∑ x ∈ T, x) = (∑ x ∈ U, x) + ∑ x ∈ V, x := by
  refine ⟨T ∩ A,T \ A,inter_subset_right,?_,sdiff_subset,?_⟩
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (ht hx)).resolve_left hn
  · rw [← sum_union (by simp [disjoint_left]; grind : Disjoint (T ∩ A) (T \ A))]
    congr 1
    ext
    simp

lemma row_mem {x : ℕ} :
    x ∈ spanRows D b m L ↔ ∃ i < m, ∃ z ∈ L, D * (i+1)+(b+z) = x := by
  simp [spanRows, Prod.exists, and_assoc]

lemma row_digit (hd : Dom D b L) {x : ℕ} (hx : x ∈ spanRows D b m L) :
    1 ≤ x / D ∧ x / D ≤ m ∧ ∃ z ∈ L, x % D = b + z := by
  obtain ⟨i,hi,z,hz,rfl⟩ := row_mem.mp hx
  have h := (hd.1 z hz).2
  rw [Nat.mul_add_div (by omega : D > 0),Nat.div_eq_of_lt h,Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  exact ⟨by omega,by omega,z,hz,rfl⟩

lemma digit_split (V : Finset ℕ) (d : ℕ) :
    (∑ x ∈ V, x) = d * (∑ x ∈ V, x / d) + ∑ x ∈ V, x % d := by
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => (Nat.div_add_mod x d).symm

lemma digit_lower (hd : Dom D b L) {V : Finset ℕ} (hv : V ⊆ spanRows D b m L) :
    V.card ≤ (∑ x ∈ V, x / D) ∧ b * V.card ≤ ∑ x ∈ V, x % D := by
  constructor
  · simpa using (sum_le_sum (s := V) fun x hx => (row_digit hd (hv hx)).1)
  · have hh (x) (hx : x ∈ V) : b ≤ x % D := by
      obtain ⟨y,_,hy⟩ := (row_digit hd (hv hx)).2.2
      omega
    simpa [mul_comm] using (sum_le_sum hh)

theorem add_rows (ha : Free A) (hg : Gaps A L) (hd : Dom D b L)
    (hc : Budget D m C (spanRows D b m L))
    (hs : (∑ x ∈ A, x) + C < D + b) :
    Free (A ∪ spanRows D b m L) := by
  have order (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ spanRows D b m L) : x < y := by
    have h := single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i) hx
    obtain ⟨i,_,z,_,rfl⟩ := row_mem.mp hy
    rw [mul_add, mul_one]
    omega
  intro x hx T ht hlt he
  rcases mem_union.mp hx with hx|hx
  · apply ha x hx T _ hlt he
    exact fun y hy => (mem_union.mp (ht hy)).resolve_right (fun h => (order x hx y h).not_ge (hlt y hy).le)
  obtain ⟨U,V,hu,hv,vt,eq⟩ := split_set ht
  have u : (∑ z ∈ U, z) ≤ ∑ z ∈ A, z := sum_le_sum_of_subset hu
  obtain ⟨xp,xm,z,hz,xr⟩ := row_digit hd hx
  obtain ⟨zb,zd⟩ := hd.1 z hz
  have xe := Nat.div_add_mod x D
  rw [digit_split V D] at eq
  by_cases hq : (∑ y ∈ V, y / D) < x / D
  · have e := hc V hv (hq.trans_le xm)
    have j := Nat.mul_le_mul_left D hq
    rw [Nat.mul_succ] at j
    omega
  have hq' := Nat.le_of_not_lt hq
  have hge := Nat.mul_le_mul_left D hq'
  have v1 : V.card = 1 := by
    by_cases emp : V = ∅
    · simp only [emp, sum_empty] at hq'
      omega
    have wp := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
    by_contra hn
    have hlarge := Nat.mul_le_mul_left b (show 2 ≤ V.card by omega)
    have h := (digit_lower hd hv).2
    omega
  obtain ⟨y,hy⟩ := card_eq_one.mp v1
  subst V
  have yl := hlt y (vt (mem_singleton_self _))
  obtain ⟨w,hw,yr⟩ := (row_digit hd (hv (mem_singleton_self y))).2.2
  simp only [sum_singleton] at eq hq' hge
  have yq : y / D ≤ x / D := Nat.div_le_div_right (le_of_lt yl)
  have qeq : y / D = x / D := by omega
  have ye := Nat.div_add_mod y D
  rw [qeq] at ye eq
  exact hg z hz w hw (by omega) U hu (by omega)

lemma basic_budget (hd : Dom D b L) (M : ℕ) (hM : ∀ x ∈ L, b + x ≤ M) :
    Budget D m ((m-1)*M) (spanRows D b m L) := by
  intro V hv hq
  have c := (digit_lower hd hv).1
  have e (x) (hx : x ∈ V) : x % D ≤ M := by
    obtain ⟨z,hz,h⟩ := (row_digit hd (hv hx)).2.2
    exact h.trans_le (hM z hz)
  apply (sum_le_sum e).trans
  simpa using Nat.mul_le_mul_right M (show V.card ≤ m-1 by omega)

def grid (D r : ℕ) (L : Finset ℕ) :=
  (range (r+1) ×ˢ L).image fun p => D*p.1 + p.2

lemma grid_mem {r x : ℕ} :
    x ∈ grid D r L ↔ ∃ i ≤ r, ∃ z ∈ L, D * i + z = x := by
  simp [grid, Prod.exists, and_assoc]

theorem lift_gaps {r : ℕ} (hg : Gaps A L) (hd : Dom D b L)
    (hc : Budget D r C (spanRows D b m L))
    (hs : (∑ x ∈ A, x) + C + b ≤ D) :
    Gaps (A ∪ spanRows D b m L) (grid D r L) := by
  intro x hx y hy hlt T ht he
  obtain ⟨i,hi,w,hw,rfl⟩ := grid_mem.mp hx
  obtain ⟨j,_,z,hz,rfl⟩ := grid_mem.mp hy
  have wb := (hd.1 w hw).1
  have zb := (hd.1 z hz).1
  obtain ⟨U,V,hu,hv,_,eq⟩ := split_set ht
  have u : (∑ t ∈ U, t) ≤ ∑ t ∈ A, t := sum_le_sum_of_subset hu
  rw [digit_split V D] at eq
  by_cases hq : j + (∑ v ∈ V, v / D) < i
  · have h := hc V hv (by omega)
    have h' := Nat.mul_le_mul_left D hq
    rw [Nat.mul_succ,mul_add] at h'
    omega
  have h := Nat.mul_le_mul_left D (le_of_not_gt hq)
  rw [mul_add] at h
  by_cases h0 : V = ∅
  · simp only [h0,sum_empty,mul_zero,add_zero] at h eq
    have hj : j ≤ i := by
      by_contra! hh
      have h' := Nat.mul_le_mul_left D hh
      rw [Nat.mul_succ] at h'
      omega
    have ji := Nat.mul_le_mul_left D hj
    exact hg w hw z hz (by omega) U hu (by omega)
  · have p := Nat.mul_le_mul_left b (show 1 ≤ V.card from card_pos.mpr (nonempty_iff_ne_empty.mpr h0))
    rw [mul_one] at p
    have q := (digit_lower hd hv).2
    omega

def base : Finset ℕ := {1,2,4,8}
def one : Finset ℕ := {0}
def layerA := spanRows 24 1 55 one
def first := base ∪ layerA
def offsets := grid 24 45 one
def layerB := spanRows 52566 1081 9 offsets
def second := first ∪ layerB
def tiles := grid 52566 7 offsets
def layerC := spanRows 140150272 369043 43 tiles
def third := second ∪ layerC

lemma base_free : Free base := by
  intro x hx T ht hlt
  have hT : T ⊆ base.filter (· < x) := fun t h => mem_filter.mpr ⟨ht h,hlt t h⟩
  apply ne_of_lt
  apply lt_of_le_of_lt (sum_le_sum_of_subset hT)
  have h : ∀ n ∈ base, (∑ i ∈ base.filter (· < n), i) < n := by decide
  exact h x hx

lemma domA : Dom 24 1 one := by unfold Dom; decide
lemma sumBase : (∑ x ∈ base, x) = 15 := by decide

lemma one_gaps : Gaps base one := by
  intro x hx y hy h
  simp [one] at hx hy
  omega

lemma memA {x r : ℕ} (h : x ∈ spanRows 24 1 r one) : x % 24 = 1 ∧ 1 ≤ x / 24 ∧ x / 24 ≤ r := by
  obtain ⟨hx,hu,z,hz,eq⟩ := row_digit (x := x) (m := r) domA h
  simp [one] at hz
  exact ⟨by omega,hx,hu⟩

lemma digitsA {V : Finset ℕ} {r : ℕ} (hv : V ⊆ spanRows 24 1 r one) :
    10 * V.card ≤ (∑ x ∈ V, x / 24) + 45 ∧ (∑ x ∈ V, x % 24) = V.card := by
  have h (x) (hx : x ∈ V) := memA (hv hx)
  constructor
  · let W : Finset ℕ := {25,49,73,97,121,145,169,193,217}
    let e := fun x : ℕ => 10 - x / 24
    have ex : (∑ x ∈ W, e x) = 45 := by decide +revert
    have sub : V.filter (fun x => 0 < e x) ⊆ W := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      obtain ⟨a,b,_⟩ := h x hx
      simp only [W,mem_insert,mem_singleton]
      unfold e at he
      omega
    have he : (∑ x ∈ V, e x) ≤ 45 := by
      rw [← ex,← sum_filter_of_ne (p := fun x => 0 < e x)
        (fun x _ h => Nat.pos_of_ne_zero h) (s := V)]
      exact sum_le_sum_of_subset sub
    have hu : ∑ _x ∈ V, (10:ℕ) ≤ (∑ x ∈ V, x / 24) + ∑ x ∈ V, e x := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun x _ => by unfold e; omega
    simp only [sum_const,smul_eq_mul] at hu
    omega
  · simpa using (sum_congr (s₁ := V) rfl (fun x hx => (h x hx).1))

lemma budgetA (r : ℕ) : Budget 24 55 9 (spanRows 24 1 r one) := by
  intro V hv hq
  have h := digitsA hv
  omega

lemma gapBudgetA (r : ℕ) : Budget 24 45 8 (spanRows 24 1 r one) := by
  intro V hv hq
  have h := digitsA hv
  omega

lemma freeA : Free first := by
  unfold first layerA
  apply add_rows base_free one_gaps domA (budgetA 55)
  rw [sumBase]
  decide

lemma gapsA : Gaps first offsets := by
  unfold first layerA offsets
  apply lift_gaps one_gaps domA (gapBudgetA 55)
  rw [sumBase]

lemma offsets_iff (x : ℕ) : x ∈ offsets ↔ x ≤ 1080 ∧ x % 24 = 0 := by
  unfold offsets
  rw [grid_mem]
  simp only [one,mem_singleton,exists_eq_left,add_zero]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hx,he⟩
    exact ⟨x / 24,by omega,by omega⟩

lemma domB : Dom 52566 1081 offsets := by
  refine ⟨?_,by decide⟩
  intro z hz
  have h := (offsets_iff z).mp hz
  omega

lemma digitsB {r : ℕ} {V : Finset ℕ} (hv : V ⊆ spanRows 52566 1081 r offsets) :
    (∑ x ∈ V, x % 52566) ≤ 1993 * (∑ x ∈ V, x / 52566) + 672 := by
  let W : Finset ℕ := {54583,54607,54631,54655,54679,54703,54727}
  let e := fun x : ℕ => x % 52566 - 1993 * (x / 52566)
  have ex : (∑ x ∈ W, e x) = 672 := by decide +revert
  have sub : V.filter (fun x => 0 < e x) ⊆ W := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨a,_,z,hz,eq⟩ := row_digit domB (hv hx)
    have zt := (offsets_iff z).mp hz
    simp only [W,mem_insert,mem_singleton]
    unfold e at he
    have h₁ : x / 52566 = 1 := by omega
    have h₂ : x = 53647 + z := by omega
    omega
  have he : (∑ x ∈ V, e x) ≤ 672 := by
    rw [← ex,← sum_filter_of_ne (p := fun x => 0 < e x)
      (fun x _ h => Nat.pos_of_ne_zero h) (s := V)]
    exact sum_le_sum_of_subset sub
  apply le_trans _ (Nat.add_le_add_left he _)
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by unfold e; omega

lemma budgetB (r : ℕ) : Budget 52566 9 16616 (spanRows 52566 1081 r offsets) := by
  intro V hv hq
  have h := digitsB hv
  omega

lemma gapBudgetB (r : ℕ) : Budget 52566 7 12966 (spanRows 52566 1081 r offsets) := by
  intro V hv hq
  have h := digit_lower domB hv
  have g (x) (hx : x ∈ V) : x % 52566 ≤ 2161 := by
    obtain ⟨z,hz,eq⟩ := (row_digit domB (hv hx)).2.2
    have zt := (offsets_iff z).mp hz
    omega
  have s := sum_le_sum g
  simp only [sum_const,smul_eq_mul] at s
  omega

lemma image_sum {R : Type} [AddCommMonoid R] {Y : Finset ℕ}
    (d c t : ℕ) (h : ∀ y ∈ Y, c+y < d)
    (f : ℕ → R) (j : ℕ) :
    (∑ x ∈ ((range t ×ˢ Y).image fun p => d*(p.1+j)+(c+p.2)), f x) =
      ∑ i ∈ range t, ∑ y ∈ Y, f (d*(i+j)+(c+y)) := by
  rw [sum_image, sum_product]
  intro p hp q hq he
  have hh := h _ (mem_product.mp hp).2
  have hh' := h _ (mem_product.mp hq).2
  have e := congrArg (fun x => x / d) he
  dsimp only at e he
  rw [Nat.mul_add_div (by omega : d>0), Nat.mul_add_div (by omega : d>0),
      Nat.div_eq_of_lt hh,Nat.div_eq_of_lt hh'] at e
  have e' : p.1 = q.1 := by omega
  rw [e'] at he
  exact Prod.ext e' (by omega)

lemma row_sum {R : Type} [AddCommMonoid R] (hd : Dom D b L) (f : ℕ → R) (r : ℕ) :
    (∑ x ∈ spanRows D b r L, f x) =
      ∑ i ∈ range r, ∑ z ∈ L, f (D*(i+1)+(b+z)) :=
  image_sum _ _ _ (fun _ hx => (hd.1 _ hx).2) f 1

lemma grid_sum {R : Type} [AddCommMonoid R] (hd : ∀ z ∈ L, z < D) (f : ℕ → R) (r : ℕ) :
    (∑ x ∈ grid D r L, f x) =
      ∑ i ∈ range (r+1), ∑ z ∈ L, f (D*i+z) := by
  simpa only [grid, zero_add,add_zero] using (image_sum D 0 (r+1)
    (Y := L) (by simpa using hd) f 0)

lemma sum_row_nat (hd : Dom D b L) (r : ℕ) :
    (∑ x ∈ spanRows D b r L, x) =
      L.card * (D * (r*(r-1)/2+r)) + r * (L.card * b + ∑ z ∈ L, z) := by
  rw [row_sum hd]
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_range_id, mul_one, card_range]
  rw [sum_add_distrib,sum_const,smul_eq_mul]

lemma sep (h : (∑ x ∈ A, x) < D+b) (m : ℕ) (L : Finset ℕ) :
    Disjoint A (spanRows D b m L) := by
  rw [disjoint_left]
  intro x hx hy
  have e := single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hx
  obtain ⟨i,_,z,_,rfl⟩ := row_mem.mp hy
  rw [mul_add, mul_one] at e
  omega

lemma sum_first : (∑ x ∈ first, x) = 37030 := by
  unfold first layerA
  have h : (∑ x ∈ base, x) < 24+1 := by rw [sumBase]; decide
  rw [sum_union (sep h _ _),sumBase,sum_row_nat domA]
  simp [one]

lemma freeB : Free second := by
  unfold second layerB
  apply add_rows freeA gapsA domB (budgetB 9)
  rw [sum_first]
  decide

lemma gapsB : Gaps second tiles := by
  unfold second tiles layerB
  apply lift_gaps gapsA domB (gapBudgetB 9)
  rw [sum_first]
  decide

lemma bound_offsets (z) (hz : z ∈ offsets) : z ≤ 1080 := ((offsets_iff z).mp hz).1

lemma bound_tiles (z) (hz : z ∈ tiles) : z ≤ 369042 := by
  unfold tiles at hz
  obtain ⟨i,hi,w,hw,rfl⟩ := grid_mem.mp hz
  have e := bound_offsets w hw
  omega

lemma init_bound : ∀ z ∈ one, z < 24 := by simp [one]

lemma mid_bound : ∀ z ∈ offsets, z < 52566 :=
  fun z hz => lt_of_le_of_lt (bound_offsets z hz) (by decide)

lemma count_grid (h : ∀ z ∈ L, z < D) (r : ℕ) :
    (grid D r L).card = (r+1)*L.card := by
  simpa using (grid_sum h (fun _ => (1:ℕ)) r)

lemma count_offsets : offsets.card = 46 := by
  unfold offsets
  rw [count_grid init_bound]
  simp [one]

lemma count_tiles : tiles.card = 368 := by
  unfold tiles
  rw [count_grid mid_bound, count_offsets]

lemma mass_offsets : (∑ z ∈ offsets, z) = 24840 := by
  unfold offsets
  rw [grid_sum init_bound]
  simp only [one,sum_singleton,add_zero]
  change (∑ i ∈ range 46, 24*i) = 24840
  rw [← mul_sum,sum_range_id]
  rfl

lemma sum_second : (∑ x ∈ second, x) = 109519744 := by
  unfold second layerB
  have h : (∑ x ∈ first, x) < 52566+1081 := by rw [sum_first]; decide
  rw [sum_union (sep h _ _),sum_first,sum_row_nat domB,count_offsets,mass_offsets]

lemma domC : Dom 140150272 369043 tiles := by
  refine ⟨?_,by decide⟩
  intro z hz
  have h := bound_tiles z hz
  omega

lemma freeC : Free third := by
  unfold third layerC
  apply add_rows freeB gapsB domC (basic_budget domC 738085
    (fun z hz => by have h := bound_tiles z hz; omega))
  rw [sum_second]
  decide

def scale : ℕ := 100000000000000
def wt (x : ℕ) : ℕ := scale / x

def acc (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => acc f n + f n

lemma acc_eq (f : ℕ → ℕ) (n : ℕ) : (∑ i ∈ range n, f i) = acc f n := by
  induction n with
  | zero => simp [acc]
  | succ i ih => rw [sum_range_succ,ih,acc]

lemma certA : (∑ x ∈ first, wt x) = 206365980646812 := by
  have e : (∑ x ∈ base, wt x) = 187500000000000 := by decide
  unfold first layerA
  have h : (∑ x ∈ base, x) < 24+1 := by rw [sumBase]; decide
  rw [sum_union (sep h _ _),e,row_sum domA]
  simp only [one,sum_singleton,add_zero]
  rw [acc_eq]
  decide +kernel

lemma certB : (∑ x ∈ layerB, wt x) = 243505557934 := by
  unfold layerB
  rw [row_sum domB]
  have inner (i : ℕ) : (∑ z ∈ offsets, wt (52566*(i+1)+(1081+z))) =
      acc (fun j => wt (52566*(i+1)+(1081+24*j))) 46 := by
    unfold offsets
    rw [grid_sum init_bound]
    simp only [one,sum_singleton,add_zero]
    rw [acc_eq]
  simp_rw [inner]
  rw [acc_eq]
  decide +kernel

lemma certC : 1139959120 ≤ ∑ x ∈ layerC, wt x := by
  unfold layerC
  rw [row_sum domC]
  let f := fun i : ℕ => 368 * wt (140150272*(i+1)+738085)
  have inner (i : ℕ) : f i ≤ ∑ z ∈ tiles, wt (140150272*(i+1)+(369043+z)) := by
    have h (z) (hz : z ∈ tiles) :
        wt (140150272*(i+1)+738085) ≤ wt (140150272*(i+1)+(369043+z)) := by
      have t := bound_tiles z hz
      unfold wt
      exact Nat.div_le_div_left (by omega) (by omega)
    have hh := sum_le_sum h
    rw [sum_const, smul_eq_mul,count_tiles] at hh
    exact hh
  apply le_trans _ (sum_le_sum fun i _ => inner i)
  rw [acc_eq]
  decide +kernel

lemma certAB : (∑ x ∈ second, wt x) = 206609486204746 := by
  have h : (∑ x ∈ first, x) < 52566+1081 := by rw [sum_first]; decide
  have a : Disjoint first layerB := sep h 9 offsets
  unfold second
  rw [sum_union a,certA,certB]

lemma combine_bounds {U V : Finset ℕ} (ha : (∑ x ∈ U, wt x) = 206609486204746)
    (hb : 1139959120 ≤ ∑ x ∈ V, wt x) (h : Disjoint U V) :
    206610626163866 ≤ ∑ x ∈ U ∪ V, wt x := by
  rw [sum_union h, ha]
  omega

lemma disjointC : Disjoint second layerC := by
  have j : (∑ x ∈ second, x) < 140150272+369043 := by rw [sum_second]; decide
  exact sep j 43 tiles

lemma cert : 206610626163866 ≤ ∑ x ∈ second ∪ layerC, wt x :=
  @combine_bounds second layerC certAB certC disjointC

lemma wt_bound (x : ℕ) :
    (wt x : ℝ) ≤ (scale : ℝ) * (1 / (x:ℝ)) := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp [wt]
  rw [← mul_div_assoc, mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self scale x

lemma real_bound {F : Finset ℕ} (h : 206610626163866 ≤ ∑ x ∈ F, wt x) :
    (2.0661062616 : ℝ) < ∑ x ∈ F, 1 / (x:ℝ) := by
  have h' : (206610626163866 : ℝ) ≤ ∑ x ∈ F, (wt x : ℝ) := by
    exact_mod_cast h
  have w := h'.trans (sum_le_sum (fun x _ => wt_bound x))
  rw [← mul_sum] at w
  unfold scale at w
  push_cast at w
  linarith only [w]


def Goal (c : ℝ) : Prop :=
  ∃ A : Set ℕ, A.Infinite ∧
    (∀ a ∈ A, 0 < a ∧ ∀ T : Finset ℕ, (∀ b ∈ T, b ∈ A ∧ b < a) → T.sum (fun b => b) ≠ a) ∧
      ∃ s : ℝ, HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s ∧ c < s

theorem extend {F : Finset ℕ} (hF : Free F) {c : ℝ}
    (hc : c < ∑ x ∈ F, 1 / (x:ℝ)) : Goal c := by
  classical
  let M := (∑ x ∈ F, x) + 1
  have mp : 0 < M := Nat.succ_pos _
  let v := fun i : ℕ => M * 2^i
  have vm : StrictMono v := fun _ _ h => Nat.mul_lt_mul_of_pos_left
    (pow_right_strictMono₀ (by decide : (1:ℕ)<2) h) mp
  have vp (i) : M ≤ v i := by simpa [v] using vm.monotone (Nat.zero_le i)
  have ltM (x) (hx : x ∈ F) : x < M :=
    Nat.lt_succ_of_le (single_le_sum (f := fun t => t) (fun _ _ => Nat.zero_le _) hx)
  let A : Set ℕ := (F : Set ℕ) ∪ Set.range v
  have dis : Disjoint (F : Set ℕ) (Set.range v) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨i,rfl⟩
    exact (ltM _ hx).not_ge (vp i)
  have span (i : ℕ) : (∑ x ∈ F, x) + (∑ j ∈ range i, v j) + 1 = v i := by
    induction i with
    | zero => simp [v,M]
    | succ i ih =>
      rw [sum_range_succ,show v (i+1) = v i * 2 by simp [v,pow_succ,mul_assoc]]
      omega
  refine ⟨A,(Set.infinite_range_of_injective vm.injective).mono Set.subset_union_right,?_,?_⟩
  · intro a ha
    rcases ha with ha|⟨i,rfl⟩
    · refine ⟨?_,?_⟩
      · exact Nat.pos_of_ne_zero (by simpa using (hF a ha ∅ (empty_subset _) (by simp)).symm)
      · intro T ht
        refine hF a ha T ?_ (fun x hx => (ht x hx).2)
        intro x hx
        obtain ⟨h,hl⟩ := ht x hx
        rcases h with h|⟨i,rfl⟩
        · exact h
        · exact ((hl.trans (ltM a ha)).not_ge (vp i)).elim
    · refine ⟨mp.trans_le (vp i),?_⟩
      intro T ht
      have hT : T ⊆ F ∪ (range i).image v := by
        intro x hx
        obtain ⟨h,hl⟩ := ht x hx
        apply mem_union.mpr
        rcases h with h|⟨j,rfl⟩
        · exact Or.inl h
        · exact Or.inr (mem_image.mpr ⟨j,mem_range.mpr (vm.lt_iff_lt.mp hl),rfl⟩)
      have dj : Disjoint F ((range i).image v) := by
        rw [disjoint_left]
        intro x hx hv
        obtain ⟨j,_,rfl⟩ := mem_image.mp hv
        exact (ltM _ hx).not_ge (vp j)
      apply ne_of_lt
      apply lt_of_le_of_lt (sum_le_sum_of_subset hT)
      rw [sum_union dj, sum_image vm.injective.injOn]
      exact Nat.lt_of_succ_le (span i).le
  · let f := fun x : ℕ => (1:ℝ)/(x:ℝ)
    have h0 : Summable ((F : Set ℕ).indicator f) :=
      summable_of_ne_finset_zero (s := F) (fun x hx => Set.indicator_of_notMem hx _)
    have h1 : Summable ((Set.range v).indicator f) := by
      apply (vm.injective.summable_iff (fun x hx => Set.indicator_of_notMem hx _)).mp
      have sg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
      apply (sg.mul_right (1/(M:ℝ))).congr
      intro i
      rw [Function.comp_apply,Set.indicator_of_mem (Set.mem_range_self i)]
      simp [f,v,mul_comm,one_div]
    have h : Summable (A.indicator f) := by
      unfold A
      rw [Set.indicator_union_of_disjoint dis]
      exact h0.add h1
    refine ⟨_,hasSum_subtype_iff_indicator.mpr h.hasSum,hc.trans_le ?_⟩
    apply le_trans _ (h.sum_le_tsum F (fun i _ =>
      Set.indicator_nonneg (fun x _ => by unfold f; positivity) i))
    exact le_of_eq (sum_congr rfl fun x hx => (Set.indicator_of_mem (show x ∈ A from Or.inl hx) f).symm)

lemma bridge (F : Finset ℕ) (h : Free F) (g : 206610626163866 ≤ ∑ x ∈ F, wt x) :
    Goal 2.0661062616 := extend h (real_bound g)

theorem constructive_lower : Goal 2.0661062616 :=
  bridge (second ∪ layerC) freeC cert

theorem erdos_partial : (
letI := Classical.propDecidable;
let subsetSumFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, 0 < a ∧ ∀ T : Finset ℕ, (∀ b ∈ T, b ∈ A ∧ b < a) → T.sum (fun b => b) ≠ a;
∃ A : Set ℕ, A.Infinite ∧ subsetSumFree A ∧
  ∃ s : ℝ, HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s ∧ 2.0661062616 < s
) := constructive_lower

/- The first 428 terms already answer Yang's question (2009, p. 755).
   A separate certificate makes this implication independent of layer C. -/
section Short
set_option maxRecDepth 4096

def eight := spanRows 52566 1081 8 offsets
def shortPrefix := insert 474175 (first ∪ eight)

lemma shortSub : shortPrefix ⊆ second := by
  intro x hx
  simp only [shortPrefix,second,mem_insert,mem_union] at hx ⊢
  rcases hx with rfl|h|h
  · exact Or.inr (row_mem.mpr ⟨8,by decide,0,
      (offsets_iff 0).mpr (by decide),by decide⟩)
  · exact Or.inl h
  obtain ⟨i,hi,z,hz,rfl⟩ := (row_mem (D:=52566) (b:=1081) (m:=8) (L:=offsets)).mp h
  exact Or.inr (row_mem.mpr ⟨i,by omega,z,hz,rfl⟩)

lemma shortNew : 474175 ∉ first ∪ eight := by
  intro h
  rw [mem_union] at h
  rcases h with h|h
  · have t : 474175 ≤ ∑ x ∈ first, x :=
      single_le_sum (f := fun t => t) (fun _ _ => Nat.zero_le _) h
    rw [sum_first] at t
    omega
  obtain ⟨i,hi,z,hz,eq⟩ := (row_mem (D:=52566) (b:=1081) (m:=8) (L:=offsets)).mp h
  have := bound_offsets z hz
  omega

lemma disjointEight : Disjoint first eight :=
  sep (by rw [sum_first];decide : (∑ x ∈ first, x) < 52566+1081) 8 offsets

lemma shortCard : shortPrefix.card = 428 := by
  have cardRows {D b : ℕ} {L : Finset ℕ} (hd : Dom D b L) (m : ℕ) :
      (spanRows D b m L).card = m*L.card := by
    simpa using row_sum hd (fun _ => (1:ℕ)) m
  have h : (∑ x ∈ base, x) < 24+1 := by rw [sumBase]; decide
  rw [shortPrefix,card_insert_of_notMem shortNew,card_union_of_disjoint disjointEight,
    first,layerA,eight,card_union_of_disjoint (sep h _ _),cardRows domA,cardRows domB,
    count_offsets]
  decide

lemma shortCert : (∑ x ∈ shortPrefix, wt x) = 206600007068466 := by
  have eightWt : (∑ x ∈ eight, wt x) = 233815529052 := by
    unfold eight
    rw [row_sum domB]
    have inner (i : ℕ) : (∑ z ∈ offsets, wt (52566*(i+1)+(1081+z))) =
        acc (fun j => wt (52566*(i+1)+(1081+24*j))) 46 := by
      unfold offsets
      rw [grid_sum init_bound]
      simp only [one,sum_singleton,add_zero]
      rw [acc_eq]
    simp_rw [inner]
    rw [acc_eq]
    decide +kernel
  rw [shortPrefix,sum_insert shortNew,sum_union disjointEight,certA,eightWt]
  decide

theorem yang_prefix : shortPrefix.card = 428 ∧ Free shortPrefix ∧
    (2.066 : ℝ) < ∑ x ∈ shortPrefix, 1 / (x:ℝ) := by
  refine ⟨shortCard,fun x hx T hT => freeB x (shortSub hx) T (hT.trans shortSub),?_⟩
  have h : (206600007068466 : ℝ) = ∑ x ∈ shortPrefix, (wt x : ℝ) := by
    exact_mod_cast shortCert.symm
  have w := h.le.trans (sum_le_sum fun x _ => wt_bound x)
  rw [← mul_sum] at w
  unfold scale at w
  push_cast at w
  linarith only [w]

theorem yang_question : Goal 2.066 :=
  @extend shortPrefix yang_prefix.2.1 2.066 yang_prefix.2.2

end Short

section Compact

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The compact witness uses five complete rows and 37 terms of the sixth. -/
def seq326 : List ℕ :=
  [1,2,4,8] ++ (List.range 55).map (fun i => 24*(i+1)+1) ++
    (List.range 6).flatMap (fun r =>
      (List.range (if r = 5 then 37 else 46)).map (fun j => 46515*(r+1)+1081+24*j))

def compactSet : Finset ℕ := seq326.toFinset

/-- Bit s records a reachable sum. No future query exceeds 281035. -/
def runCheck : List ℕ → ℕ → Bool
  | [], _ => true
  | x::xs, s => !s.testBit x && runCheck xs ((s ||| (s <<< x)) % (2^281036))

lemma checkedBits : runCheck seq326 1 = true := by decide +kernel
lemma checkedIncreasing : seq326.Pairwise (· < ·) := by decide +kernel
lemma checkedBounds : seq326.all (fun a => 0 < a ∧ a < 281036) = true := by decide +kernel
lemma compactNodup : seq326.Nodup := checkedIncreasing.imp (fun h => ne_of_lt h)

lemma runCheck_sound (P : Finset ℕ) (xs : List ℕ) (s : ℕ)
    (hb : ∀ x ∈ xs, x < 281036) (ho : xs.Pairwise (· < ·))
    (hi : ∀ T : Finset ℕ, T ⊆ P → (∑ y ∈ T, y) < 281036 → s.testBit (∑ y ∈ T, y) = true)
    (hc : runCheck xs s = true) :
    ∀ x ∈ xs, ∀ T : Finset ℕ, T ⊆ P ∪ xs.toFinset →
      (∀ y ∈ T, y < x) → (∑ y ∈ T, y) ≠ x := by
  induction xs generalizing P s with
  | nil => simp
  | cons a xs ih =>
    simp only [runCheck, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp ho
    intro x hx T hT hlt
    rcases List.mem_cons.mp hx with rfl|hx
    · have hsub : T ⊆ P := by
        intro y hy
        apply (mem_union.mp (hT hy)).resolve_right
        intro he
        have := hlt y hy
        rcases List.mem_cons.mp (List.mem_toFinset.mp he) with he|he
        · omega
        exact (ha y he).not_ge this.le
      intro he
      have hbit := hi T hsub (he ▸ hb x List.mem_cons_self)
      rw [he,hc.1] at hbit
      contradiction
    have hinv (U : Finset ℕ) (hU : U ⊆ insert a P) (hu : (∑ y ∈ U, y) < 281036) :
        ((s ||| (s <<< a)) % (2^281036)).testBit (∑ y ∈ U, y) = true := by
      rw [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases hm : a ∈ U
      · have hsub : U.erase a ⊆ P := fun y hy =>
          (mem_insert.mp (hU (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
        have he := sum_erase_add _ (fun y => y) hm
        have hv := hi _ hsub (by omega)
        rw [← he]
        simp [hv,show (∑ y ∈ U.erase a, y)+a < 281036 by omega]
      have hsub : U ⊆ P := by
        intro y hy
        exact (mem_insert.mp (hU hy)).resolve_left (by rintro rfl;contradiction)
      simp [hu,hi U hsub hu]
    apply ih (insert a P) _ (fun y hy => hb y (List.mem_cons_of_mem _ hy)) ht hinv hc.2 x hx T _ hlt
    simpa [union_insert,insert_union] using hT

theorem compactFree : Free compactSet := by
  intro x hx T hT he
  apply runCheck_sound ∅ seq326 1 _ checkedIncreasing _ checkedBits x (List.mem_toFinset.mp hx) T _ he
  · intro y hy
    have h := List.all_eq_true.mp checkedBounds y hy
    simpa using (show 0 < y ∧ y < 281036 by simpa using h).2
  · intro U hU _
    rw [subset_empty.mp hU]
    simp
  simpa [compactSet] using hT

lemma compactCard : compactSet.card = 326 := by
  rw [compactSet,List.toFinset_card_of_nodup compactNodup]
  decide +kernel

lemma compactTotal : (∑ x ∈ compactSet, x) + 1 = 42887522 := by
  rw [compactSet,List.sum_toFinset _ compactNodup]
  decide +kernel

def before326 := (seq326.take 325).toFinset

lemma compactWeight : (∑ x ∈ compactSet, wt x) = 206600070813661 := by
  rw [compactSet,List.sum_toFinset _ compactNodup]
  decide +kernel

lemma wt_upper (x : ℕ) : (scale : ℝ) * (1 / (x : ℝ)) ≤ (wt x : ℝ) + 1 := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp [wt]
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  have h : scale ≤ (scale / x + 1) * x := by
    have := Nat.mod_add_div scale x
    have := Nat.mod_lt scale (by omega : 0 < x)
    rw [add_mul,one_mul,mul_comm]
    omega
  exact_mod_cast h

theorem before_crossing : before326.card = 325 ∧
    (∑ x ∈ before326, 1 / (x:ℝ)) < 2.066 := by
  have hn : (seq326.take 325).Nodup := compactNodup.take
  have hp : before326.card = 325 := by
    rw [before326,List.toFinset_card_of_nodup hn]
    decide +kernel
  have hb : (∑ x ∈ before326, wt x) = 206599714986096 := by
    rw [before326,List.sum_toFinset _ hn]
    decide +kernel
  have he : (∑ x ∈ before326, (wt x : ℝ)) = 206599714986096 := by exact_mod_cast hb
  have h := sum_le_sum (s:=before326) (fun x _ => wt_upper x)
  rw [← mul_sum,sum_add_distrib,he,sum_const,hp,nsmul_eq_mul,mul_one] at h
  unfold scale at h
  push_cast at h
  exact ⟨hp,by linarith only [h]⟩

theorem witness326 : compactSet.card = 326 ∧ Free compactSet ∧
    (2.066 : ℝ) < ∑ x ∈ compactSet, 1 / (x:ℝ) := by
  refine ⟨compactCard,compactFree,?_⟩
  have h : (206600070813661 : ℝ) = ∑ x ∈ compactSet, (wt x : ℝ) := by
    exact_mod_cast compactWeight.symm
  have w := h.le.trans (sum_le_sum fun x _ => wt_bound x)
  rw [← mul_sum] at w
  unfold scale at w
  push_cast at w
  linarith only [w]

theorem compact_answer : Goal 2.066 :=
  @extend compactSet compactFree 2.066 witness326.2.2

end Compact

end ReciprocalBlocks

#print axioms ReciprocalBlocks.erdos_partial
#print axioms ReciprocalBlocks.yang_prefix
#print axioms ReciprocalBlocks.yang_question
#print axioms ReciprocalBlocks.before_crossing
#print axioms ReciprocalBlocks.witness326
#print axioms ReciprocalBlocks.compact_answer
