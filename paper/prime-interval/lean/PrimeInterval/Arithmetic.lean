import PrimeInterval.Bits

open Finset
open scoped Classical
noncomputable section
namespace PrimeInterval

lemma stripe_mem {d r k : ℕ} (h : k < 2^r) :
    (stripe d r).testBit (d*k) = true := by
  induction r generalizing k with
  | zero => simp [show k=0 by simpa using h,stripe]
  | succ r ih =>
    rw [stripe,Nat.testBit_or,Bool.or_eq_true]
    by_cases ht : k < 2^r
    · exact Or.inl (ih ht)
    rw [pow_succ] at h
    right
    rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,Bool.and_eq_true,decide_eq_true_eq,← Nat.mul_sub]
    exact ⟨Nat.mul_le_mul_left d (by omega),ih (by omega)⟩

lemma stripe_only {d r k : ℕ} (h : (stripe d r).testBit k = true) : d ∣ k := by
  induction r generalizing k with
  | zero =>
    rw [stripe,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    simp [h]
  | succ r ih =>
    rw [stripe,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,Bool.and_eq_true,decide_eq_true_eq] at h
    have hd := dvd_add (ih h.2) (dvd_mul_right d (2^r))
    rwa [Nat.sub_add_cancel h.1] at hd

lemma sieve_small {p : ℕ} (hp : p.Prime) :
    (p ≤ 64 || Nat.gcd p (Nat.factorial 64) == 1) = true := by
  by_cases h : p ≤ 64
  · simp [h]
  have hn : ¬p ∣ Nat.factorial 64 := fun hh => h ((hp.dvd_factorial).mp hh)
  simp [hp.coprime_iff_not_dvd.mpr hn]

lemma divisible_odd {i p : ℕ} (hp : 2 ≤ p) (hd : p ∣ 2*i+1) :
    ∃ j u, p = 2*j+3 ∧ i = p*u+(j+1) := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd p ∧ Odd v := Nat.odd_mul.mp (hv ▸ (show Odd (2*i+1) from ⟨i,rfl⟩))
  obtain ⟨j,hj⟩ := ho.1
  obtain ⟨u,hu⟩ := ho.2
  refine ⟨j-1,u,by omega,?_⟩
  rw [hu,mul_add,mul_one,← mul_assoc,mul_comm p 2,mul_assoc] at hv
  omega

lemma bound_bits {i a : ℕ} (h : (((1:ℕ) <<< a)-1).testBit i = true) : i < a := by
  rwa [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h

def orbitIndex (bits : ℕ) := (range (2^25)).filter (fun p => bits.testBit p)

lemma orbit_marked {i u a r j : ℕ} (hl : a ≤ j) (hu : j < a+r) (h : (markAt u j).testBit i = true) :
    (marksAt u a r).testBit i = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [marksAt,Nat.testBit_or,Bool.or_eq_true]
    rcases lt_or_eq_of_le (show j ≤ a+r by omega) with ht|ht
    · exact Or.inl (ih ht)
    exact Or.inr (ht ▸ h)

lemma orbit_unmarked {i j u bits b : ℕ}
    (blocks : ∀ k < b, goodAt u bits (128*k) = true)
    (hi : bits.testBit i = true) (hj : j < 128*b) :
    (markAt u j).testBit i = false := by
  have hs := blocks (j/128) (by omega)
  rw [goodAt,beq_iff_eq] at hs
  have ht := congrArg (fun x : ℕ => x.testBit i) hs
  change (bits &&& marksAt u (128*(j/128)) 128).testBit i = (0:ℕ).testBit i at ht
  rw [Nat.testBit_and,hi,Bool.true_and,Nat.zero_testBit] at ht
  exact Bool.eq_false_iff.mpr (fun h =>
    Bool.false_ne_true (ht.symm.trans (orbit_marked (by omega) (by omega) h)))

lemma residue_correct {i u j p t : ℕ} (hp : p = 2*j+3) (he : i+u = p*t+(j+1)) :
    residueAt u j = i % p := by
  unfold residueAt
  rw [← hp]
  have hv := Nat.mod_lt u (by omega : 0 < p)
  have hu := Nat.mod_add_div u p
  have h : j+1+p-u%p+p*t = i+p*(u/p+1) := by rw [mul_add,mul_one];omega
  have := congrArg (fun x => x % p) h
  simpa only [Nat.add_mul_mod_self_left] using this

lemma orbit_prime {u bits b i : ℕ} (hl : 1 ≤ u)
    (hb : 2*(33554432+u) ≤ 256*b*(256*b))
    (blocks : ∀ k < b, goodAt u bits (128*k) = true) (h : i ∈ orbitIndex bits) :
    3 ≤ 2*(i+u)+1 ∧ (2*(i+u)+1).Prime := by
  obtain ⟨hh,ht⟩ := mem_filter.mp h
  have hi := mem_range.mp hh
  refine ⟨by omega,Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩⟩
  intro d hd hs hdv
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hle : p ≤ d := Nat.minFac_le (by omega)
  have hx := Nat.sqrt_lt.mpr (show 2*(i+u)+1 < 256*b*(256*b) by omega)
  obtain ⟨j,t,hj,hu⟩ := divisible_odd hp.two_le (dvd_trans (Nat.minFac_dvd d) hdv)
  apply Bool.false_ne_true
  refine (orbit_unmarked (j:=j) blocks ht (by omega)).symm.trans ?_
  rw [markAt,← hj,ite_eq_left (sieve_small hp),Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,residue_correct hj hu]
  have := Nat.mod_add_div i p
  refine ⟨by omega,?_⟩
  rw [show i-i%p=p*(i/p) by omega]
  apply stripe_mem
  rw [offsetDepth,Nat.log2_eq_log_two]
  exact lt_of_le_of_lt (Nat.div_le_div_right (show i ≤ 33554432 by omega))
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)

lemma layer_iff {d h : ℕ} (_hd : h ≤ d) (j i : ℕ) :
    (layers d ((1 <<< h)-1) j).testBit i = true ↔
      ∃ q r, q < 2^j ∧ r < h ∧ i = d*q+r := by
  induction j generalizing i with
  | zero =>
    rw [layers,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact ⟨fun h => ⟨0,i,by decide,h,by simp⟩,by
      rintro ⟨q,r,hq,hr,hi⟩
      rw [show q=0 by omega,mul_zero,zero_add] at hi
      omega⟩
  | succ j ih =>
    simp only [layers,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,Nat.shiftLeft_eq d j,ih,pow_succ]
    constructor
    · rintro (⟨q,r,hq,hr,hi⟩|⟨hl,q,r,hq,hr,hi⟩)
      · exact ⟨q,r,by omega,hr,hi⟩
      exact ⟨q+2^j,r,by omega,hr,by rw [mul_add];omega⟩
    rintro ⟨q,r,hq,hr,rfl⟩
    by_cases ht : q < 2^j
    · exact Or.inl ⟨q,r,ht,hr,rfl⟩
    have hu := Nat.mul_le_mul_left d (not_lt.mp ht)
    exact Or.inr ⟨by omega,q-2^j,r,by omega,hr,by rw [Nat.mul_sub];omega⟩

lemma tall_low_test {h q r j : ℕ} (hq : q < 2^j) (hr : r < 2*h) :
    (layers (52*h) ((1 <<< h)-1) j).testBit (52*h*q+r) = true ↔ r < h := by
  rw [layer_iff (by omega)]
  refine ⟨?_,fun h => ⟨q,r,hq,h,rfl⟩⟩
  rintro ⟨p,s,hp,hs,he⟩
  rcases lt_trichotomy q p with hl|hl|hl
  · have hh := Nat.mul_le_mul_left (52*h) hl
    rw [Nat.mul_succ] at hh
    omega
  · subst p
    omega
  have hh := Nat.mul_le_mul_left (52*h) hl
  rw [Nat.mul_succ] at hh
  omega

def tallSplit (x j h : ℕ) :=
  let y := x &&& layers (52*h) ((1 <<< h)-1) j
  y ||| ((x ^^^ y) <<< (25*h))

lemma tall_split_iff (x j h i : ℕ) :
    (tallSplit x j h).testBit i = true ↔
     (x.testBit i = true ∧ (layers (52*h) ((1 <<< h)-1) j).testBit i = true) ∨
     (25*h ≤ i ∧ x.testBit (i-25*h) = true ∧
      (layers (52*h) ((1 <<< h)-1) j).testBit (i-25*h) ≠ true) := by
  simp only [tallSplit,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_xor,
    Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  cases x.testBit (i-25*h) <;>
    cases (layers (52*h) ((1 <<< h)-1) j).testBit (i-25*h) <;> simp

def tallGrouped (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, 2^(26*i)*f i

lemma tall_next (n : ℕ) (f : ℕ → ℕ) :
    tallGrouped (n+1) f = 2^26*tallGrouped n (fun i => f (i+1))+f 0 := by
  simp only [tallGrouped,sum_range_succ',Nat.mul_zero,pow_zero,one_mul,mul_sum]
  apply congrArg (· + f 0)
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_succ,pow_add]
  ring

lemma tall_bit {f : ℕ → ℕ} (hf : ∀ i, f i < 2^26) (n m : ℕ) {j : ℕ} (hj : j < 26) :
    (tallGrouped n f).testBit (26*m+j) = (if m<n then f m else 0).testBit j := by
  induction n generalizing f m with
  | zero => simp [tallGrouped]
  | succ n ih =>
    rw [tall_next,Nat.testBit_two_pow_mul_add _ (hf 0)]
    cases m with
    | zero => simp [hj]
    | succ m =>
      rw [ite_eq_right (by omega),show 26*(m+1)+j-26=26*m+j by omega]
      simp only [Nat.succ_lt_succ_iff]
      exact ih (fun i => hf (i+1)) m

lemma tall_stripe (t : ℕ) : stripe 26 t = tallGrouped (2^t) (fun _ => 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨m,j,hj,rfl⟩ : ∃ m j, j < 26 ∧ i = 26*m+j :=
    ⟨i/26,i%26,by omega,by omega⟩
  rw [tall_bit (by intro;decide) _ _ hj]
  by_cases h : j=0
  · subst j
    by_cases ht : m<2^t
    · simp [ht,stripe_mem ht]
    rw [ite_eq_right ht,Nat.zero_testBit]
    apply Bool.eq_false_iff.mpr
    intro hh
    have hu : ∀ u x : ℕ, (stripe 26 u).testBit x = true → x < 26*2^u := by
      intro u x hx
      induction u generalizing x with
      | zero =>
        rw [stripe,Nat.testBit_one_eq_true_iff_self_eq_zero] at hx
        simp [hx]
      | succ u ih =>
        rw [stripe,Nat.testBit_or,Bool.or_eq_true] at hx
        rw [pow_succ]
        rcases hx with hx|hx
        · have := ih x hx
          omega
        rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,Bool.and_eq_true] at hx
        have := ih _ hx.2
        omega
    have := hu _ _ hh
    omega
  have he : (stripe 26 t).testBit (26*m+j) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have := stripe_only hh
    omega
  rw [he]
  symm
  split
  · exact Bool.eq_false_iff.mpr (fun hh => h (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh))
  exact Nat.zero_testBit _

def poly26 (P : Finset ℕ) := ∑ p ∈ P, 2^(26*p)

def OrbitPlaced (bits x j h : ℕ) : Prop := ∀ i, x.testBit i = true ↔
  ∃ q r, q < 2^j ∧ r < h ∧ i = 26*h*q+r ∧ bits.testBit (h*q+r) = true

variable {bits z : ℕ}

lemma orbit_step {x j h : ℕ} (hx : OrbitPlaced bits x j (2*h)) :
    OrbitPlaced bits (tallSplit x j h) (j+1) h := by
  intro i
  simp only [OrbitPlaced,show 26*(2*h)=52*h by omega] at hx
  rw [tall_split_iff,hx,hx,pow_succ]
  constructor
  · rintro (⟨⟨q,r,hq,hr,rfl,hb⟩,hl⟩|⟨hi,⟨q,r,hq,hr,he,hb⟩,hl⟩)
    · exact ⟨2*q,r,by omega,(tall_low_test hq hr).mp hl,by ring,by
        rw [show h*(2*q)=2*h*q by ring];exact hb⟩
    rw [he,ne_eq,tall_low_test hq hr] at hl
    refine ⟨2*q+1,r-h,by omega,by omega,?_,?_⟩
    · rw [show 26*h*(2*q+1)=52*h*q+26*h by ring]
      omega
    rw [show h*(2*q+1)=2*h*q+h by ring,show 2*h*q+h+(r-h)=2*h*q+r by omega]
    exact hb
  rintro ⟨p,r,hp,hr,rfl,hb⟩
  obtain ⟨q,hq⟩ : ∃ q, p = 2*q ∨ p = 2*q+1 := ⟨p/2,by omega⟩
  have hl : q < 2^j := by omega
  rcases hq with rfl|rfl
  · rw [show 26*h*(2*q)=52*h*q by ring]
    rw [show h*(2*q)=2*h*q by ring] at hb
    exact Or.inl ⟨⟨q,r,hl,by omega,rfl,hb⟩,(tall_low_test hl (by omega : r<2*h)).mpr hr⟩
  rw [show 26*h*(2*q+1)=52*h*q+26*h by ring]
  rw [show h*(2*q+1)=2*h*q+h by ring,add_assoc] at hb
  right
  rw [show 52*h*q+26*h+r-25*h=52*h*q+(h+r) by omega,ne_eq,tall_low_test hl (by omega : h+r<2*h)]
  exact ⟨by omega,⟨q,h+r,hl,by omega,rfl,hb⟩,by omega⟩


lemma orbit_all {x a : ℕ} (hx : OrbitPlaced bits x a (2^(25-a)))
    (k : ℕ) (hk : a+k ≤ 25) :
    OrbitPlaced bits (runExpand x a k) (a+k) (2^(25-(a+k))) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    have hh := ih (by omega)
    rw [show 25-(a+k)=(24-(a+k))+1 by omega,pow_succ'] at hh
    rw [runExpand,expandOnce,show 25-(a+(k+1))=24-(a+k) by omega,Nat.shiftLeft_eq,one_mul]
    exact orbit_step hh

lemma orbit_finite (trim : bits &&& ((1 <<< 33554432)-1) = bits) {i : ℕ} (hh : bits.testBit i = true) : i < 2^25 := by
  rw [← trim,Nat.testBit_and,Bool.and_eq_true] at hh
  exact bound_bits (a:=33554432) hh.2

lemma orbit_launch (trim : bits &&& ((1 <<< 33554432)-1) = bits) : OrbitPlaced bits bits 0 (2^(25-0)) := by
  intro i
  exact ⟨fun hi => ⟨0,i,by decide,orbit_finite trim hi,by simp,by simpa using hi⟩,by
    rintro ⟨q,r,hq,_,e,h⟩
    rw [show q=0 by omega,mul_zero,zero_add] at e h
    rwa [e]⟩

theorem orbit_bits (layout : OrbitPlaced bits z 25 (2^(25-25))) (i : ℕ) : z.testBit i = true ↔ ∃ q ∈ orbitIndex bits, i = 26*q := by
  have he := layout i
  rw [show 25-25=0 by decide,pow_zero] at he
  simp only [one_mul,mul_one] at he
  simp only [orbitIndex,mem_filter,mem_range]
  rw [he]
  constructor
  · rintro ⟨q,r,hq,hr,hi,hb⟩
    rw [show r=0 by omega,add_zero] at hi hb
    exact ⟨q,⟨hq,hb⟩,hi⟩
  rintro ⟨q,⟨hq,hb⟩,hi⟩
  exact ⟨q,0,hq,by decide,by simpa using hi,by simpa using hb⟩

lemma orbit_index_lt {p : ℕ} (hp : p ∈ orbitIndex bits) : p < 2^25 :=
  mem_range.mp (mem_filter.mp hp).1

theorem orbit_identity (layout : OrbitPlaced bits z 25 (2^(25-25))) : z = poly26 (orbitIndex bits) := by
  have he : poly26 (orbitIndex bits) = tallGrouped (2^25) (fun p => (bits.testBit p).toNat) := by
    rw [poly26,orbitIndex,sum_filter,tallGrouped]
    apply sum_congr rfl
    intro i _
    cases bits.testBit i <;> simp
  rw [he]
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨m,j,hj,rfl⟩ : ∃ m j, j<26 ∧ i=26*m+j := ⟨i/26,i%26,by omega,by omega⟩
  rw [tall_bit (by intro p;cases bits.testBit p <;> decide) _ _ hj]
  apply Bool.eq_iff_iff.mpr
  rw [orbit_bits layout]
  by_cases ht : m < 2^25
  · rw [ite_eq_left ht,Nat.testBit_bool_toNat,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨q,hq,he⟩
      have : q=m := by omega
      subst q
      exact ⟨by omega,(mem_filter.mp hq).2⟩
    rintro ⟨rfl,h⟩
    exact ⟨m,mem_filter.mpr ⟨mem_range.mpr ht,h⟩,by omega⟩
  rw [ite_eq_right ht,Nat.zero_testBit]
  exact ⟨by rintro ⟨q,hq,he⟩; have := orbit_index_lt hq;omega,by simp⟩



def tallTest (z a b t : ℕ) :=
  ((z + stripe 26 26 * (33554432 - t)) >>> (26*(a/2-1)+25)) &&& stripe 26 b == stripe 26 b

def choices (n : ℕ) :=
  (Icc 486539265 553648127).filter fun p =>
    p.Prime ∧ (n-p).Prime ∧ n-p ∈ Icc 486539265 553648127

def pairs (P Q : Finset ℕ) (m : ℕ) := P.filter (fun p => ∃ q ∈ Q, p+q=m)

variable {P Q : Finset ℕ}

lemma cross_coeff {n : ℕ} (h : ∀ p ∈ P, ∀ q ∈ Q, p+q<n)
    {p : ℕ} (hp : p ∈ P) :
    (∑ q ∈ Q, 2^(26*p)*2^(26*q)) =
      ∑ m ∈ range n, if p ∈ pairs P Q m then 2^(26*m) else 0 := by
  have he : (range n).filter (fun m => p ∈ pairs P Q m) = Q.image (fun q => p+q) := by
    ext m
    simp only [mem_filter,mem_range,pairs,hp,mem_image,true_and]
    exact ⟨fun t => t.2,fun t => ⟨by obtain ⟨q,hq,rfl⟩ := t;exact h _ hp _ hq,t⟩⟩
  rw [← sum_filter,he,sum_image (by intro a ha b hb hh;exact Nat.add_left_cancel hh)]
  apply sum_congr rfl
  intro q _
  rw [mul_add,pow_add]

lemma cross_bias (d : ℕ) (hp : P ⊆ range (2^25)) (hq : Q ⊆ range (2^25)) :
    poly26 P * poly26 Q + stripe 26 26 * d =
    tallGrouped (2^26) (fun m => (pairs P Q m).card+d) := by
  have ht : ∀ p ∈ P, ∀ q ∈ Q, p+q<2^26 := by
    intro p h q h'
    have := mem_range.mp (hp h)
    have := mem_range.mp (hq h')
    omega
  have hh : poly26 P * poly26 Q = ∑ m ∈ range (2^26), 2^(26*m)*(pairs P Q m).card := by
    unfold poly26
    rw [sum_mul_sum,sum_congr (rfl : P = P) (fun _ h => cross_coeff ht h),sum_comm]
    apply sum_congr rfl
    intro m _
    have he : P.filter (fun p => p ∈ pairs P Q m) = pairs P Q m := by
      ext p
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
    rw [← sum_filter,he,sum_const,smul_eq_mul,mul_comm]
  rw [hh,tall_stripe,tallGrouped,sum_mul,tallGrouped,← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [mul_one,mul_add]

def PrimeBlock (C z : ℕ) (P : Finset ℕ) :=
  z = poly26 P ∧ P ⊆ range (2^25) ∧
    ∀ p ∈ P, 3 ≤ 2*p+1+C ∧ Nat.Prime (2*p+1+C)

lemma cross_read {a b t m C D z y : ℕ} (hp : PrimeBlock C z P) (hq : PrimeBlock D y Q)
    (ht : 0 < t) (ht' : t ≤ 33554432)
    (hw : tallTest (z*y) a b t = true)
    (ha : 2 ≤ a) (hea : a % 2 = 0) (hl : a ≤ m) (hu : m < a + 2*2^b)
    (hm : m < 2^27) (he : Even m) (hc : C = 486539264) (hd : D = 486539264) :
    t ≤ (choices (m+C+D)).card := by
  let u := m/2-1
  let i := u-(a/2-1)
  have hb := stripe_mem (d:=26) (show i < 2^b by unfold i u; rw [Nat.even_iff] at he;omega)
  rw [tallTest,beq_iff_eq] at hw
  have hv := congrArg (fun n : ℕ => n.testBit (26*i)) hw
  change ( _ &&& stripe 26 b).testBit (26*i) = (stripe 26 b).testBit (26*i) at hv
  rw [Nat.testBit_and,Nat.testBit_shiftRight,hb,Bool.and_true] at hv
  have hn : ∀ x, (pairs P Q x).card+(33554432-t) < 2^26 := by
    intro x
    have hs : P.card ≤ 33554432 := (card_le_card hp.2.1).trans_eq (card_range (2^25))
    have h' : (pairs P Q x).card ≤ P.card := card_filter_le _ _
    omega
  rw [show 26*(a/2-1)+25+26*i=26*u+25 by unfold i u;omega,
    hp.1,hq.1,cross_bias _ hp.2.1 hq.2.1,tall_bit hn _ _ (by decide),ite_eq_left (by unfold u;omega)] at hv
  have hz := Nat.ge_two_pow_of_testBit hv
  apply le_trans (b:=(pairs P Q u).card) (by omega)
  apply card_le_card_of_injOn (fun p => 2*p+1+C)
  · intro p h
    obtain ⟨hs,q,hq',hh⟩ := mem_filter.mp h
    have h₁ := hp.2.2 p hs
    have h₂ := hq.2.2 q hq'
    rw [Nat.even_iff] at he
    unfold u at hh
    change 2*p+1+C ∈ choices (m+C+D)
    have hpp := mem_range.mp (hp.2.1 hs)
    have hqq := mem_range.mp (hq.2.1 hq')
    have eq : m+C+D-(2*p+1+C)=2*q+1+D := by omega
    apply mem_filter.mpr
    rw [eq]
    exact ⟨mem_Icc.mpr (by omega),h₁.2,h₂.2,mem_Icc.mpr (by omega)⟩
  intro p _ q _ heq
  change 2*p+1+C=2*q+1+C at heq
  omega

end PrimeInterval
