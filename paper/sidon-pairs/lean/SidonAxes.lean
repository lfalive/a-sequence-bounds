import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Decoding the two types of endpoint labels

The two copies of the parabola have opposite signs. Two axis
coordinates separate the mixed sums. A final additive coordinate
can separate the two pure types when the endpoints are not ordered. -/

namespace SidonAxes

variable {K U D : Type*} [Field K] [AddCommGroup U] [AddCommGroup D]

def left (a : K) (u : U) (s : D) : K × K × U × U × D := (a,a^2,u,0,s)

def right (a : K) (v : U) (t : D) : K × K × U × U × D := (-a,-a^2,0,v,-t)

/-- A prescribed nonvertical difference has a unique ordered representation. -/
theorem solve (two : (2 : K) ≠ 0) (d e : K) (hd : d ≠ 0) :
    ∃ a b : K, a ≠ b ∧ a - b = d ∧ a^2 - b^2 = e := by
  let a := (e/d + d)/2
  let b := (e/d - d)/2
  have h : a - b = d := by
    unfold a b
    apply mul_right_cancel₀ two
    rw [sub_mul,div_mul_cancel₀ _ two,div_mul_cancel₀ _ two]
    ring
  refine ⟨a,b,sub_ne_zero.mp (h ▸ hd),h,?_⟩
  have hs : a + b = e/d := by
    unfold a b
    apply mul_right_cancel₀ two
    rw [add_mul,div_mul_cancel₀ _ two,div_mul_cancel₀ _ two]
    ring
  rw [sq_sub_sq,h,hs,div_mul_cancel₀ _ hd]

theorem recover (two : (2 : K) ≠ 0) {a b c d : K}
    (h : a + b = c + d) (he : a^2 + b^2 = c^2 + d^2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hz : 2 * ((a-c)*(a-d)) = 0 := by
    linear_combination (a - b - c - d) * h + he
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left two) with h₁|h₁
  · have ht := sub_eq_zero.mp h₁
    exact Or.inl ⟨ht,add_left_cancel (ht ▸ h)⟩
  · have ht := sub_eq_zero.mp h₁
    rw [ht,add_comm c d] at h
    exact Or.inr ⟨ht,add_left_cancel h⟩

theorem ordered (two : (2 : K) ≠ 0) {a b c d : K} (hab : a ≠ b)
    (h : a - b = c - d) (he : a^2 - b^2 = c^2 - d^2) :
    a = c ∧ b = d := by
  have ha : a + d = c + b := by linear_combination h
  have hb : a^2 + d^2 = c^2 + b^2 := by linear_combination he
  exact ((recover two ha hb).resolve_right (fun hz => hab hz.1)).imp_right (fun h => h.symm)

variable {ι : Type*} {a b : ι → K} {u v : ι → U} {s t : ι → D}
variable {i j l r : ι}

theorem left_left (two : (2 : K) ≠ 0) (ha : Function.Injective a)
    (h : left (a i) (u i) (s i) + left (a j) (u j) (s j) =
      left (a l) (u l) (s l) + left (a r) (u r) (s r)) :
    (i = l ∧ j = r) ∨ (i = r ∧ j = l) := by
  have h₁ : a i + a j = a l + a r := congrArg Prod.fst h
  have h₂ : a i ^ 2 + a j ^ 2 = a l ^ 2 + a r ^ 2 :=
    congrArg (fun z => z.2.1) h
  exact (recover two h₁ h₂).imp (fun q => ⟨ha q.1,ha q.2⟩) (fun q => ⟨ha q.1,ha q.2⟩)

theorem right_right (two : (2 : K) ≠ 0) (hb : Function.Injective b)
    (h : right (b i) (v i) (t i) + right (b j) (v j) (t j) =
      right (b l) (v l) (t l) + right (b r) (v r) (t r)) :
    (i = l ∧ j = r) ∨ (i = r ∧ j = l) := by
  have h₁ : -b i + -b j = -b l + -b r := congrArg Prod.fst h
  have h₂ : -(b i ^ 2) + -(b j ^ 2) = -(b l ^ 2) + -(b r ^ 2) :=
    congrArg (fun z => z.2.1) h
  have h₃ : b i + b j = b l + b r := by linear_combination -h₁
  have h₄ : b i ^ 2 + b j ^ 2 = b l ^ 2 + b r ^ 2 := by linear_combination -h₂
  exact (recover two h₃ h₄).imp (fun q => ⟨hb q.1,hb q.2⟩) (fun q => ⟨hb q.1,hb q.2⟩)

theorem mixed (two : (2 : K) ≠ 0) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : a i ≠ b j)
    (h : left (a i) (u i) (s i) + right (b j) (v j) (t j) =
      left (a l) (u l) (s l) + right (b r) (v r) (t r)) :
    i = l ∧ j = r := by
  have h₁ : a i - b j = a l - b r := by
    simp only [sub_eq_add_neg];exact congrArg Prod.fst h
  have h₂ : a i ^ 2 - b j ^ 2 = a l ^ 2 - b r ^ 2 := by
    simp only [sub_eq_add_neg];exact congrArg (fun z => z.2.1) h
  have hh := ordered two hab h₁ h₂
  exact ⟨ha hh.1,hb hh.2⟩

theorem mixed_ne_left (hv : v j ≠ 0) :
    left (a i) (u i) (s i) + right (b j) (v j) (t j) ≠
    left (a l) (u l) (s l) + left (a r) (u r) (s r) := by
  intro h
  exact hv (add_left_cancel (show 0 + v j = 0 + 0 from congrArg (fun z => z.2.2.2.1) h))

theorem mixed_ne_right (hu : u i ≠ 0) :
    left (a i) (u i) (s i) + right (b j) (v j) (t j) ≠
    right (b l) (v l) (t l) + right (b r) (v r) (t r) := by
  intro h
  exact hu (add_right_cancel (show u i + 0 = 0 + 0 from congrArg (fun z => z.2.2.1) h))

theorem pure_ne (hh : s i + s j + (t l + t r) ≠ 0) :
    left (a i) (u i) (s i) + left (a j) (u j) (s j) ≠
    right (b l) (v l) (t l) + right (b r) (v r) (t r) := by
  intro h
  have he : s i + s j = -t l + -t r := congrArg (fun z => z.2.2.2.2) h
  apply hh
  rw [he,←neg_add,neg_add_cancel]

end SidonAxes
