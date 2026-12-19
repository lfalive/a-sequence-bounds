module

public import CyclicRepresentatives

/-! Four cyclic rows chosen after projection. The main result is
    `CyclicFour.at_31`. For a fixed set of 619 distinct integers,
    a random affine map and four overlapping-window estimates leave
    at most 124 empty cells in a nine by thirty-one grid. -/

@[expose] public section

open Finset SidonSubsets CyclicRepresentatives
open scoped Classical
noncomputable section
namespace CyclicFour

/-! The four rows of a two-dimensional binary cube admit two possible
orders of translation. Pick the better order before rounding the first
pair of intersections. -/

def Cover (A B C D : Finset ℕ) : Prop :=
  ∃ z v : ℕ, ∀ i < 31,
    i ∉ A ∨ (i+z)%31 ∉ B ∨ (i+v)%31 ∉ C ∨ (i+z+v)%31 ∉ D

lemma transpose {A B C D : Finset ℕ} (h : Cover A B C D) : Cover A C B D := by
  obtain ⟨z,v,h⟩ := h
  refine ⟨v,z,fun i hi => ?_⟩
  rw [add_right_comm i v z]
  rcases h i hi with hh|hh|hh|hh
  · exact Or.inl hh
  · exact Or.inr (Or.inr (Or.inl hh))
  · exact Or.inr (Or.inl hh)
  exact Or.inr (Or.inr (Or.inr hh))

lemma eleven {a b : ℕ} (h : a+b ≤ 11) : a*b < 31 := by
  have h' := Nat.mul_le_mul h h
  rcases le_total a b with hh|hh
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
    nlinarith
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
  nlinarith

lemma along {A B C D : Finset ℕ} (h : A.card*B.card+C.card*D.card < 372) :
    Cover A B C D := by
  let F z := skipped A B 31 z
  let G z := skipped C D 31 z
  have ht : (∑ z ∈ range 31, ((F z).card+(G z).card)) < ∑ _ ∈ range 31, 12 := by
    rw [sum_add_distrib]
    simpa using (Nat.add_le_add (shift_sum 31 A B) (shift_sum 31 C D)).trans_lt h
  obtain ⟨z,_,hz⟩ := exists_lt_of_sum_lt ht
  obtain ⟨v,hv⟩ := shift_bound (by decide : 0 < 31) (F z) (G z)
  have he : (skipped (F z) (G z) 31 v).card=0 := by
    have := eleven (a:=(F z).card) (b:=(G z).card) (by omega)
    omega
  refine ⟨z,v,fun i _ => ?_⟩
  by_contra! hh
  have hpos : 0 < (skipped (F z) (G z) 31 v).card := by
    refine card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hh.1,hh.2.1⟩,
      mem_filter.mpr ⟨hh.2.2.1,?_⟩⟩⟩
    rw [Nat.mod_add_mod,add_right_comm i v z]
    exact hh.2.2.2
  omega

lemma product54 {a b : ℕ} (h : a+b ≤ 54) : a*b < 744 := by
  have h' := Nat.mul_le_mul h h
  rcases le_total a b with hh|hh
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
    nlinarith
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
  nlinarith

lemma square {A B C D : Finset ℕ} (h : A.card+B.card+C.card+D.card ≤ 54) :
    Cover A B C D := by
  have hp := product54 (a:=A.card+D.card) (b:=B.card+C.card) (by omega)
  by_cases he : A.card*B.card+C.card*D.card < 372
  · exact along he
  apply transpose
  apply along
  nlinarith only [hp,he]

/-! Choose two rows in each of two classes modulo three.
    Reduction modulo nine recovers both binary digit sums. -/

def duet (f : ℕ → ℕ) (a : ℕ) := f a + f ((a+3)%9)

lemma pick_two (f : ℕ → ℕ) (r : ℕ) (hr : r < 3) :
    ∃ a < 9, a%3=r ∧ 3*duet f a ≤ 2*(f r+f (r+3)+f (r+6)) := by
  by_cases h₁ : 3*(f r+f (r+3)) ≤ 2*(f r+f (r+3)+f (r+6))
  · refine ⟨r,by omega,by omega,?_⟩
    rwa [duet,show (r+3)%9=r+3 by omega]
  by_cases h₂ : 3*(f (r+3)+f (r+6)) ≤ 2*(f r+f (r+3)+f (r+6))
  · refine ⟨r+3,by omega,by omega,?_⟩
    rwa [duet,show (r+3+3)%9=r+6 by omega]
  refine ⟨r+6,by omega,by omega,?_⟩
  rw [duet,show (r+6+3)%9=r by omega]
  omega

lemma pick_block (f : ℕ → ℕ) (h : (∑ a ∈ range 9, f a) < 125) :
    ∃ a < 9, ∃ b < 9, a%3≠b%3 ∧ duet f a+duet f b ≤ 54 := by
  obtain ⟨a,ha,ha',h₀⟩ := pick_two f 0 (by decide)
  obtain ⟨b,hb,hb',h₁⟩ := pick_two f 1 (by decide)
  obtain ⟨c,hc,hc',h₂⟩ := pick_two f 2 (by decide)
  norm_num at h₀ h₁ h₂
  simp only [sum_range_succ,sum_range_zero] at h
  by_cases hu : duet f a+duet f b ≤ 54
  · exact ⟨a,ha,b,hb,by omega,hu⟩
  by_cases hv : duet f b+duet f c ≤ 54
  · exact ⟨b,hb,c,hc,by omega,hv⟩
  exact ⟨a,ha,c,hc,by omega,by omega⟩

lemma sweep (E : ℕ → Finset ℕ) (h : (∑ a ∈ range 9, (E a).card) < 125) :
    ∃ a < 9, ∃ b < 9, a%3≠b%3 ∧
      Cover (E a) (E b) (E ((a+3)%9)) (E ((b+3)%9)) := by
  obtain ⟨a,ha,b,hb,he,hf⟩ := pick_block (fun i => (E i).card) h
  unfold duet at hf
  exact ⟨a,ha,b,hb,he,square (by simpa only [add_assoc,add_left_comm,add_comm] using hf)⟩

lemma identify {a b x y u v : ℕ} (ha : a < 9) (hb : b < 9) (hab : a%3≠b%3)
    (hx : x ≤ 2) (hy : y ≤ 2) (hu : u ≤ 2) (hv : v ≤ 2)
    (he : (b+9-a)*x+3*y ≡ (b+9-a)*u+3*v [MOD 9]) :
    x=u ∧ y=v := by
  generalize hd : b+9-a=d at he
  have h₁ : d%3 ≠ 0 := by omega
  have hm := Nat.ModEq.of_dvd (by decide : 3 ∣ 9) he
  have hxu : x=u := by
    unfold Nat.ModEq at hm
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mul_mod,Nat.mul_mod d u] at hm
    have hc : d%3=1 ∨ d%3=2 := by omega
    rcases hc with hh|hh <;> rw [hh] at hm <;> interval_cases x <;> omega
  subst u
  have h := Nat.ModEq.add_left_cancel' (d*x) he
  unfold Nat.ModEq at h
  exact ⟨rfl,by omega⟩

def key (a b x y : ℕ) := a+(b+9-a)*x+3*y

lemma restore {a b z v : ℕ} (ha : a < 9) (hb : b < 9) (hab : a%3≠b%3)
    {p x y : ℕ → ℕ}
    (hf : ∀ i < 31, x i ≤ 1 ∧ y i ≤ 1 ∧
      p i ≡ key a b (x i) (y i) [MOD 9] ∧
      p i ≡ i+z*x i+v*y i [MOD 31])
    {i j u w : ℕ} (hi : i < 31) (hj : j < 31) (hu : u < 31) (hw : w < 31)
    (he : p i+p j=p u+p w) : i+j ≡ u+w [MOD 31] := by
  obtain ⟨xi,yi,hi₁,hi₂⟩ := hf i hi
  obtain ⟨xj,yj,hj₁,hj₂⟩ := hf j hj
  obtain ⟨xu,yu,hu₁,hu₂⟩ := hf u hu
  obtain ⟨xw,yw,hw₁,hw₂⟩ := hf w hw
  have hm := (hi₁.add hj₁).symm
  rw [he] at hm
  have h := hm.trans (hu₁.add hw₁)
  have normalize (x₁ y₁ x₂ y₂ : ℕ) :
      key a b x₁ y₁+key a b x₂ y₂ =
        (a+a)+((b+9-a)*(x₁+x₂)+3*(y₁+y₂)) := by unfold key;ring
  rw [normalize,normalize] at h
  obtain ⟨hx,hy⟩ := identify ha hb hab
    (show x i+x j ≤ 2 by omega) (show y i+y j ≤ 2 by omega)
    (show x u+x w ≤ 2 by omega) (show y u+y w ≤ 2 by omega)
    (Nat.ModEq.add_left_cancel' (a+a) h)
  have hr := (hi₂.add hj₂).symm
  rw [he] at hr
  have hh := hr.trans (hu₂.add hw₂)
  have norm (i j : ℕ) : i+z*x i+v*y i+(j+z*x j+v*y j) =
      (i+j)+(z*(x i+x j)+v*(y i+y j)) := by ring
  rw [norm,norm,hx,hy] at hh
  exact Nat.ModEq.add_right_cancel' _ hh

section

/-! Averaged vacancies of translated arithmetic progressions. -/

variable {q : ℕ} [Fact q.Prime]

def vacancies (P : Finset (ZMod q)) (w : ℕ) :=
  (emptyMaps P (cell q 279 w 0)).card

def cnt (P : Finset (ZMod q)) (s w : ℕ) (r : ZMod q × ZMod q) :=
  total P (cell q 279 w (279*s)) r

def absent (t : ℕ) := if t=0 then 1 else 0

lemma shift_hit (i w : ℕ) (x : ZMod q) (r : ZMod q × ZMod q) :
    hit (cell q 279 w i) x (r.1,r.2+(i:ZMod q)) = hit (cell q 279 w 0) x r := by
  have he : affine (r.1,r.2+(i:ZMod q)) x ∈ cell q 279 w i ↔
      affine r x ∈ cell q 279 w 0 := by
    simp only [affine,cell,mem_image,zero_add,Nat.cast_add]
    apply exists_congr
    intro t
    apply and_congr_right
    intro _
    rw [← add_assoc,add_comm (i:ZMod q)]
    exact add_left_inj _
  simp only [hit,he]

lemma shift_total (P : Finset (ZMod q)) (i w : ℕ) (r : ZMod q × ZMod q) :
    total P (cell q 279 w i) (r.1,r.2+(i:ZMod q)) = total P (cell q 279 w 0) r :=
  sum_congr rfl fun x _ => shift_hit i w x r

lemma shift_size (P : Finset (ZMod q)) (i w : ℕ) :
    (emptyMaps P (cell q 279 w i)).card = vacancies P w := by
  symm
  refine card_bij (fun r _ => (r.1,r.2+(i:ZMod q))) ?_ ?_ ?_
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _,(shift_total P i w r).trans (mem_filter.mp hr).2⟩
  · intro r _ t _ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext h₁ (add_right_cancel h₂)
  intro r hr
  let t : ZMod q × ZMod q := (r.1,r.2-(i:ZMod q))
  have he : (t.1,t.2+(i:ZMod q)) = r := by simp [t]
  refine ⟨t,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
  rw [← shift_total P i w t,he]
  exact (mem_filter.mp hr).2

lemma shift_zero (P : Finset (ZMod q)) (s w : ℕ) :
    ∑ r, absent (cnt P s w r) = vacancies P w := by
  rw [← shift_size P (279*s)]
  simp only [absent,cnt,emptyMaps,card_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : total P (cell q 279 w (279*s)) i=0 <;> simp [h]

lemma size_run {s w : ℕ} (h : 279*(s+w) ≤ q) :
    (cell q 279 w (279*s)).card = w := by
  rw [cell,card_image_iff.mpr,card_range]
  intro i hi j hj e
  have h₀ := mem_range.mp hi
  have h₁ := mem_range.mp hj
  have h₂ := small_cast (x:=279*s+279*i) (y:=279*s+279*j) (q:=q)
    (by omega) (by omega) e
  omega

lemma shift_mass (P : Finset (ZMod q)) (s w : ℕ) (h : 279*(s+w) ≤ q) :
    ∑ r, cnt P s w r = P.card*(q*w) := by
  unfold cnt
  rw [total_mass,size_run h,ZMod.card]

lemma shift_square (P : Finset (ZMod q)) (s w : ℕ) (h : 279*(s+w) ≤ q) :
    ∑ r, (cnt P s w r)^2 = P.card*((P.card-1)*w^2+q*w) := by
  unfold cnt
  rw [total_square,size_run h,ZMod.card]

lemma split_cell {s u v : ℕ} :
    cell q 279 (u+v) (279*s) =
    cell q 279 u (279*s) ∪ cell q 279 v (279*(s+u)) := by
  ext x
  simp only [cell,mem_union,mem_image,mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rcases lt_or_ge j u with hh|hh
    · exact Or.inl ⟨j,hh,rfl⟩
    exact Or.inr ⟨j-u,by omega,congrArg (fun a : ℕ => (a:ZMod q)) (by omega)⟩
  rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
  · exact ⟨j,by omega,rfl⟩
  exact ⟨u+j,by omega,congrArg (fun a : ℕ => (a:ZMod q)) (by omega)⟩

lemma join_count (P : Finset (ZMod q)) (r : ZMod q × ZMod q) (s u v : ℕ)
    (h : 279*(s+u+v) ≤ q) :
    cnt P s (u+v) r = cnt P s u r + cnt P (s+u) v r := by
  unfold cnt total
  rw [split_cell,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have hd (hx : affine r x ∈ cell q 279 u (279*s))
      (hy : affine r x ∈ cell q 279 v (279*(s+u))) : False := by
    obtain ⟨i,hi,he⟩ := mem_image.mp hx
    obtain ⟨j,hj,hf⟩ := mem_image.mp hy
    have h₀ := mem_range.mp hi
    have h₁ := mem_range.mp hj
    have h₂ := small_cast (x:=279*s+279*i) (y:=279*(s+u)+279*j) (q:=q)
      (by omega) (by omega) (he.trans hf.symm)
    omega
  by_cases hx : affine r x ∈ cell q 279 u (279*s)
  · simp [hit,hx]
    exact hd hx
  simp [hit,hx]

end

section

/-! Charging single hits to the two ends of a moving interval. -/

lemma sharpen (x : ℕ) : 5*x + 6*absent x + (if x=1 then 2 else 0) ≤ x^2+6 := by
  unfold absent
  by_cases hx : x ≤ 2
  · interval_cases x <;> decide
  simp only [ite_eq_right (show x ≠ 0 by omega),ite_eq_right (show x ≠ 1 by omega)]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ x by omega)
  nlinarith

lemma edge (x y : ℕ) :
    2*absent y + x ≤ x^2 + 2*absent (x+y) + (if x=1 ∧ y=0 then 2 else 0) := by
  by_cases hy : y=0
  · subst y
    by_cases hx : x ≤ 1
    · interval_cases x <;> decide
    have hh : x+2 ≤ x^2 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ x by omega)
      nlinarith
    unfold absent
    split_ifs <;> omega
  have hh : x ≤ x^2 := by nlinarith [Nat.le_mul_self x]
  unfold absent
  split_ifs <;> omega

lemma fringe {y z l r x u v : ℕ} (hu : u = r+y) (hv : v = l+z)
    (h₁ : y=0 → x=r) (h₂ : z=0 → x=l) (h₃ : l+r ≤ x) :
    5*x+6*absent x+2*absent y+2*absent z+l+r ≤
    x^2+6+l^2+r^2+2*absent u+2*absent v := by
  have hx := sharpen x
  have hy := edge r y
  have hz := edge l z
  rw [← hu] at hy
  rw [← hv] at hz
  split_ifs at hx hy hz <;> omega
variable {q : ℕ} [Fact q.Prime]

lemma shifted (P : Finset (ZMod q)) (r : ZMod q × ZMod q) (w d : ℕ)
    (hd : 2*d ≤ w) (hq : 279*(w+2*d) ≤ q) :
    5*cnt P d w r+6*absent (cnt P d w r)+
    2*absent (cnt P 0 w r)+2*absent (cnt P (d+d) w r)+cnt P d d r+cnt P w d r ≤
    (cnt P d w r)^2+6+(cnt P d d r)^2+(cnt P w d r)^2+
    2*absent (cnt P 0 (w+d) r)+2*absent (cnt P d (w+d) r) := by
  apply fringe
  · rw [join_count P r 0 w d (by omega),zero_add,add_comm]
  · rw [add_comm w d,join_count P r d d w (by omega)]
  · intro h
    have h₁ := join_count P r 0 d (w-d) (by omega)
    have h₂ := join_count P r d (w-d) d (by omega)
    rw [show d+(w-d)=w by omega,zero_add] at h₁
    rw [show w-d+d=w by omega,show d+(w-d)=w by omega] at h₂
    omega
  · intro h
    have h₁ := join_count P r (d+d) (w-d) d (by omega)
    have h₂ := join_count P r d d (w-d) (by omega)
    rw [show w-d+d=w by omega] at h₁
    rw [show d+(w-d)=w by omega] at h₂
    omega
  have h₁ := join_count P r d (w-d) d (by omega)
  have h₂ := join_count P r d d (w-d-d) (by omega)
  rw [show w-d+d=w by omega,show d+(w-d)=w by omega] at h₁
  rw [show d+(w-d-d)=w-d by omega] at h₂
  omega

/-- Estimate the number of empty translates at width `w` from the
number at width `w+d`. The increments at the two ends are disjoint. -/
theorem recursion (P : Finset (ZMod q)) (w d : ℕ)
    (hd : 2*d ≤ w) (hq : 279*(w+2*d) ≤ q) :
    4*P.card*(q*w)+10*vacancies P w ≤
    P.card*(P.card-1)*(w^2+2*d^2)+6*(q*q)+4*vacancies P (w+d) := by
  have h := sum_le_sum (s:=univ) (fun r _ => shifted P r w d hd hq)
  simp only [sum_add_distrib,← mul_sum,shift_zero,sum_const,card_univ,
    Fintype.card_prod,ZMod.card,smul_eq_mul] at h
  rw [shift_mass P d w (by omega),shift_mass P d d (by omega),
    shift_mass P w d (by omega),shift_square P d w (by omega),
    shift_square P d d (by omega),shift_square P w d (by omega)] at h
  nlinarith only [h]

theorem endpoint (P : Finset (ZMod q)) (w : ℕ) (hq : 279*w ≤ q) :
    4*P.card*(q*w)+6*vacancies P w ≤ P.card*(P.card-1)*w^2+6*(q*q) := by
  have h := sum_le_sum (s:=univ) (fun r _ =>
    (Nat.le_add_right _ _).trans (sharpen (cnt P 0 w r)))
  simp only [sum_add_distrib,← mul_sum,shift_zero,sum_const,card_univ,
    Fintype.card_prod,ZMod.card,smul_eq_mul] at h
  rw [shift_mass P 0 w (by omega),shift_square P 0 w (by omega)] at h
  nlinarith only [h]

variable {t : ℕ}

/-- Use widths `100t,118t,132t,143t,152t` inside a prime field of size
`q = 55800t + r` with `0 ≤ r < 55800`. -/
theorem numeric (P : Finset (ZMod q)) (hp : P.card = 619)
    (hl : 55800*t ≤ q) (hu : q < 55800*t+55800) (ht : 1000000 ≤ t) :
    279*vacancies P (100*t) < 125*(q*q) := by
  have h₀ := recursion P (100*t) (18*t) (by omega) (by omega)
  have h₁ := recursion P (118*t) (14*t) (by omega) (by omega)
  have h₂ := recursion P (132*t) (11*t) (by omega) (by omega)
  have h₃ := recursion P (143*t) (9*t) (by omega) (by omega)
  have h₄ := endpoint P (152*t) (by omega)
  rw [hp,show 100*t+18*t=118*t by omega] at h₀
  rw [hp,show 118*t+14*t=132*t by omega] at h₁
  rw [hp,show 132*t+11*t=143*t by omega] at h₂
  rw [hp,show 143*t+9*t=152*t by omega] at h₃
  rw [hp] at h₄
  nlinarith only [h₀,h₁,h₂,h₃,h₄,Nat.mul_le_mul hu.le hu.le,
    Nat.mul_le_mul_right t hl,Nat.mul_le_mul_right t ht,ht]

def component (a i : ℕ) := (217*a+63*i)%279

lemma component_mod (a i : ℕ) : component a i ≡ a [MOD 9] ∧ component a i ≡ i [MOD 31] := by
  unfold component Nat.ModEq
  constructor <;> omega

def bins (q w : ℕ) (a i : ℕ) := cell q 279 w (component a i)

lemma all_nine (P : Finset (ZMod q)) (w : ℕ) (h : 279*vacancies P w < 125*(q*q)) :
    ∃ r, (∑ a ∈ range 9, (missed P (bins q w) 31 r a).card) < 125 := by
  have he : (∑ r, ∑ a ∈ range 9, (missed P (bins q w) 31 r a).card) =
      ∑ a ∈ range 9, ∑ i ∈ range 31, (emptyMaps P (bins q w a i)).card := by
    simp only [missed,emptyMaps,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  have hs : (∑ r, ∑ a ∈ range 9, (missed P (bins q w) 31 r a).card) <
      ∑ _ : ZMod q × ZMod q, 125 := by
    rw [he]
    simp only [bins,shift_size,sum_const,smul_eq_mul,card_range,card_univ,
      Fintype.card_prod,ZMod.card]
    nlinarith only [h]
  obtain ⟨r,_,hr⟩ := exists_lt_of_sum_lt hs
  exact ⟨r,hr⟩

end

/-! Lift the digit labels from the two Chinese remainder coordinates. -/

lemma choose_bits (E : ℕ → Finset ℕ) {a b z v i : ℕ}
    (ha : a < 9) (hb : b < 9) (hi : i < 31)
    (h : i ∉ E a ∨ (i+z)%31 ∉ E b ∨ (i+v)%31 ∉ E ((a+3)%9) ∨
      (i+z+v)%31 ∉ E ((b+3)%9)) :
    ∃ x ≤ 1, ∃ y ≤ 1,
      (i+z*x+v*y)%31 ∉ E (key a b x y%9) := by
  rcases h with hh|hh|hh|hh
  · exact ⟨0,by decide,0,by decide,by simpa [key,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt ha] using hh⟩
  · refine ⟨1,by decide,0,by decide,?_⟩
    have he : key a b 1 0%9=b := by unfold key;omega
    simpa [he] using hh
  · exact ⟨0,by decide,1,by decide,by simpa [key] using hh⟩
  refine ⟨1,by decide,1,by decide,?_⟩
  have he : key a b 1 1%9=(b+3)%9 := by unfold key;omega
  simpa [he] using hh

theorem extract {S : Finset ℕ} {q w : ℕ} [Fact q.Prime]
    (r : ZMod q × ZMod q)
    (hq : 2*279*w ≤ q)
    (hr : (∑ a ∈ range 9, (missed (S.image fun x : ℕ => (x : ZMod q))
      (bins q w) 31 r a).card) < 125) :
    ∃ f, Represents S 31 f := by
  let P := S.image fun x : ℕ => (x : ZMod q)
  let E := missed P (bins q w) 31 r
  obtain ⟨a,ha,b,hb,hab,z,v,hv⟩ := sweep E hr
  have pick (i : ℕ) : ∃ x y u : ℕ, i<31 → x≤1 ∧ y≤1 ∧ u∈S ∧
      affine r (u : ZMod q) ∈ bins q w (key a b x y%9) ((i+z*x+v*y)%31) := by
    by_cases hi : i < 31
    · obtain ⟨x,hx,y,hy,hm⟩ := choose_bits E ha hb hi (hv i hi)
      refine ⟨x,y,?_⟩
      by_contra! he
      apply hm
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),sum_eq_zero ?_⟩
      intro t ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      exact ite_eq_right ((he u).2 hx hy hu)
    exact ⟨0,0,0,fun h => (hi h).elim⟩
  choose x y f hf using pick
  let p (i : ℕ) := (affine r (f i : ZMod q)).val
  have prop (i) (hi : i < 31) :
      p i < 279*w ∧ p i ≡ key a b (x i) (y i) [MOD 9] ∧
      p i ≡ i+z*x i+v*y i [MOD 31] := by
    have h := (hf i hi).2.2.2
    obtain ⟨hl,he⟩ := decode_cell hq (Nat.mod_lt _ (by decide : 0 < 279)) h
    let m := key a b (x i) (y i)
    let n := i+z*x i+v*y i
    have ht : p i ≡ component (m%9) (n%31) [MOD 279] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt (show component (m%9) (n%31)<279 by
        unfold component;exact Nat.mod_lt _ (by decide))]
      exact he
    obtain ⟨h₁,h₂⟩ := component_mod (m%9) (n%31)
    refine ⟨hl,?_,?_⟩
    · exact ((ht.of_dvd (by decide : 9 ∣ 279)).trans h₁).trans
        (show m%9 ≡ m [MOD 9] by simp [Nat.ModEq])
    exact ((ht.of_dvd (by decide : 31 ∣ 279)).trans h₂).trans
        (show n%31 ≡ n [MOD 31] by simp [Nat.ModEq])
  refine ⟨f,fun i hi => (hf i hi).2.2.1,?_⟩
  intro i hi j hj u hu m hm he
  have hs : ((p i+p j : ℕ) : ZMod q) = ((p u+p m : ℕ) : ZMod q) := by
    simp only [Nat.cast_add,p,ZMod.natCast_zmod_val,affine]
    have ht := congrArg (fun a : ℕ => (a : ZMod q)) he
    simp only [Nat.cast_add] at ht
    calc
      _ = r.1*((f i : ZMod q)+f j)+2*r.2 := by ring
      _ = r.1*((f u : ZMod q)+f m)+2*r.2 := by rw [ht]
      _ = _ := by ring
  have e₁ := (prop i hi).1
  have e₂ := (prop j hj).1
  have e₃ := (prop u hu).1
  have e₄ := (prop m hm).1
  have hz := small_cast (x:=p i+p j) (y:=p u+p m) (by omega) (by omega) hs
  exact restore (z:=z) (v:=v) (p:=p) (x:=x) (y:=y) ha hb hab
    (fun t ht => ⟨(hf t ht).1,(hf t ht).2.1,(prop t ht).2⟩) hi hj hu hm hz

/-- Any set of 619 natural numbers admits a choice labelled by all
residues modulo 31. Equal pair sums induce equal sums of labels. -/
theorem at_31 {A : Finset ℕ} (hA : 619 ≤ A.card) : ∃ f, Represents A 31 f := by
  obtain ⟨S,hS,hn⟩ := exists_subset_card_eq hA
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (S.sup id + 1 + 55800*1000000)
  let _ : Fact q.Prime := ⟨hp⟩
  let t := q / 55800
  have ht : 1000000 ≤ t := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hl : 55800*t ≤ q := Nat.mul_div_le _ _
  have hu : q < 55800*t+55800 := by
    have hh := Nat.mod_add_div q 55800
    have hm := Nat.mod_lt q (by decide : 0 < 55800)
    change q < 55800*(q/55800)+55800
    omega
  have hx (x : ℕ) (h : x ∈ S) : x < q := by
    have : x ≤ S.sup id := le_sup (f:=id) h
    omega
  let P := S.image (fun x : ℕ => (x : ZMod q))
  have hP : P.card = 619 := by
    rw [show P.card = S.card from card_image_iff.mpr fun x h y h' =>
      small_cast (hx x h) (hx y h')]
    exact hn
  obtain ⟨r,fr⟩ := all_nine P (100*t) (numeric P hP hl hu ht)
  obtain ⟨f,hf⟩ := extract (S:=S) (w:=100*t) r (by omega) fr
  exact ⟨f,fun i hi => hS (hf.1 i hi),hf.2⟩

end CyclicFour
