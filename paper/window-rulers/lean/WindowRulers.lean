module

public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Finite deterministic components of simultaneous list selection on windows. -/
@[expose] public section
open Finset
namespace WindowRulers

def Sidon (f : ℕ → ℤ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    f a + f b = f c + f d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

variable {f : ℕ → ℤ} {A E S T : Finset ℕ} {i k n m : ℕ}

lemma Sidon.inj (h : Sidon f A) {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A)
    (he : f u = f v) : u=v := by
  rcases h u hu u hu v hv v hv (by rw [he]) with h|h <;> exact h.1

private lemma extend (h : Sidon f A)
    (h₂ : ∀ a ∈ A, ∀ b ∈ A, f i + f i ≠ f a + f b)
    (h₁ : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, f i + f a ≠ f b + f c) :
    Sidon f (insert i A) := by
  have hinj {u v : ℕ} (hu : u ∈ insert i A) (hv : v ∈ insert i A)
      (he : f u = f v) : u=v := by
    rcases mem_insert.mp hu with rfl|hu₀ <;> rcases mem_insert.mp hv with rfl|hv₀
    · rfl
    · exact (h₂ _ hv₀ _ hv₀ (by rw [he])).elim
    · exact (h₂ _ hu₀ _ hu₀ (by rw [he])).elim
    exact h.inj hu₀ hv₀ he
  have new {b c d : ℕ} (hb : b ∈ insert i A) (hc : c ∈ insert i A)
      (hd : d ∈ insert i A) (he : f i + f b = f c + f d) :
      (i=c ∧ b=d) ∨ (i=d ∧ b=c) := by
    rcases mem_insert.mp hc with rfl|hc₀
    · exact Or.inl ⟨rfl,hinj hb hd (by omega)⟩
    rcases mem_insert.mp hd with rfl|hd₀
    · exact Or.inr ⟨rfl,hinj hb hc (by omega)⟩
    rcases mem_insert.mp hb with rfl|hb₀
    · exact (h₂ _ hc₀ _ hd₀ he).elim
    exact (h₁ _ hb₀ _ hc₀ _ hd₀ he).elim
  intro a ha b hb c hc d hd he
  rcases eq_or_ne a i with rfl|ha'
  · exact new hb hc hd he
  rcases eq_or_ne b i with rfl|hb'
  · have := new ha hc hd (by omega)
    omega
  rcases eq_or_ne c i with rfl|hc'
  · have := new hd ha hb he.symm
    omega
  rcases eq_or_ne d i with rfl|hd'
  · have := new hc ha hb (by omega)
    omega
  exact h _ ((mem_insert.mp ha).resolve_left ha') _ ((mem_insert.mp hb).resolve_left hb')
    _ ((mem_insert.mp hc).resolve_left hc') _ ((mem_insert.mp hd).resolve_left hd') he

def near (k i : ℕ) := Ico (i+1-k) (i+k)
def win (k n : ℕ) := Ico n (n+k)

lemma nearby {a : ℕ} (hi : i ∈ win k n) (ha : a ∈ win k n) :
    a ∈ near k i := by
  simp only [win,near,mem_Ico] at *
  omega

def cost (k m : ℕ) := (2*k)^2 + 2*m*(2*k)^2

def forbidden (v : ℕ → ℤ) (z : ℤ) (P Q : Finset ℕ) : Finset ℤ :=
  ((P ×ˢ P).image fun x => (v x.1 + v x.2)/2 - z) ∪
  ((Q ×ˢ (P ×ˢ P)).image fun x => v x.2.1 + v x.2.2 - v x.1 - z) ∪
  ((Q ×ˢ (P ×ˢ P)).image fun x => v x.1 + v x.2.1 - v x.2.2 - z)

lemma cost_bound (v : ℕ → ℤ) (z : ℤ) (P Q : Finset ℕ)
    (hp : P.card ≤ 2*k) (hq : Q.card ≤ m) :
    (forbidden v z P Q).card ≤ cost k m := by
  have hpp : (P ×ˢ P).card ≤ (2*k)^2 := by
    rw [card_product,pow_two]
    exact Nat.mul_le_mul hp hp
  have hqp : (Q ×ˢ (P ×ˢ P)).card ≤ m*(2*k)^2 := by
    rw [card_product]
    exact Nat.mul_le_mul hq hpp
  unfold forbidden
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans hpp) (card_image_le.trans hqp)))
    (card_image_le.trans hqp)).trans
  unfold cost
  rw [mul_assoc]
  omega

def shift (σ : ℕ → ℕ → ℤ) (t : ℕ) (f : ℕ → ℤ) (i : ℕ) := f i + σ t i

def Valid (σ : ℕ → ℕ → ℤ) (T : Finset ℕ) (k : ℕ) (f : ℕ → ℤ) (S : Finset ℕ) :=
  ∀ t ∈ T, ∀ n, Sidon (shift σ t f) (S ∩ win k n)

def Separated (σ : ℕ → ℕ → ℤ) (T : Finset ℕ) (k : ℕ) (f : ℕ → ℤ)
    (A : Finset ℕ) (i : ℕ) (x : ℤ) :=
  ∀ t ∈ T, ∀ n, i ∈ win k n → ∀ a ∈ A ∩ win k n, ∀ b ∈ A ∩ win k n,
    ∀ c ∈ A ∩ win k n, x + σ t i + shift σ t f a ≠ shift σ t f b + shift σ t f c

private lemma extend_local {F : ℕ → ℤ} {x z : ℤ} {P Q G : Finset ℕ}
    (h : Sidon F S) (hs : S ⊆ P) (hg : ∀ a ∈ S, a ∉ Q → a ∈ G)
    (hv : F i = x + z) (havoid : x ∉ forbidden F z P Q)
    (hsep : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, x + z + F a ≠ F b + F c) :
    Sidon F (insert i S) := by
  unfold forbidden at havoid
  refine extend h ?_ ?_
  · intro a ha b hb he
    apply havoid
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨(a,b),mem_product.mpr ⟨hs ha,hs hb⟩,by change (F a + F b)/2 - z = x;omega⟩))
  intro a ha b hb c hc he
  by_cases ha' : a ∈ Q
  · apply havoid
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(a,b,c),mem_product.mpr ⟨ha',mem_product.mpr ⟨hs hb,hs hc⟩⟩,
        by change F b + F c - F a - z = x;omega⟩))
  by_cases hb' : b ∈ Q
  · apply havoid
    exact mem_union_right _ (mem_image.mpr
      ⟨(b,c,a),mem_product.mpr ⟨hb',mem_product.mpr ⟨hs hc,hs ha⟩⟩,
        by change F b + F c - F a - z = x;omega⟩)
  by_cases hc' : c ∈ Q
  · apply havoid
    exact mem_union_right _ (mem_image.mpr
      ⟨(c,b,a),mem_product.mpr ⟨hc',mem_product.mpr ⟨hs hb,hs ha⟩⟩,
        by change F c + F b - F a - z = x;omega⟩)
  exact hsep _ (hg _ ha ha') _ (hg _ hb hb') _ (hg _ hc hc') (by omega)

lemma Sidon.agree {g : ℕ → ℤ} (h : Sidon f S) (he : ∀ a ∈ S, g a = f a) :
    Sidon g S := by
  intro a ha b hb c hc d hd hh
  rw [he _ ha,he _ hb,he _ hc,he _ hd] at hh
  exact h _ ha _ hb _ hc _ hd hh

lemma forbidden_agree {F H : ℕ → ℤ} {P Q : Finset ℕ} {z : ℤ} (hq : Q ⊆ P)
    (he : ∀ a ∈ P, F a = H a) : forbidden F z P Q = forbidden H z P Q := by
  unfold forbidden
  refine congrArg₂ (fun u v : Finset ℤ => u ∪ v) (congrArg₂ (fun u v : Finset ℤ => u ∪ v) ?_ ?_) ?_
  · apply image_congr
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    simp only [he a ha,he b hb]
  · apply image_congr
    rintro ⟨a,b,c⟩ h
    obtain ⟨ha,hx⟩ := mem_product.mp h
    obtain ⟨hb,hc⟩ := mem_product.mp hx
    simp only [he a (hq ha),he b hb,he c hc]
  · apply image_congr
    rintro ⟨a,b,c⟩ h
    obtain ⟨ha,hx⟩ := mem_product.mp h
    obtain ⟨hb,hc⟩ := mem_product.mp hx
    simp only [he a (hq ha),he b hb,he c hc]

/-- A simultaneous repair theorem. The shifts need not be linear.
Only the initial configuration and the reserve lists need to be separated. -/
theorem repair (σ : ℕ → ℕ → ℤ) (L : ℕ → Finset ℤ)
    (hd : Disjoint E A) (hv : Valid σ T k f A)
    (hs : ∀ i ∈ E, ∀ x ∈ L i, Separated σ T k f A i x)
    (hm : ∀ i ∈ E, (E ∩ near k i).card ≤ m)
    (hl : ∀ i ∈ E, T.card * cost k m < (L i).card) :
    ∃ g, (∀ a ∈ A, g a = f a) ∧ (∀ i ∈ E, g i ∈ L i) ∧ Valid σ T k g (E ∪ A) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨f,fun _ _ => rfl,by simp,by simpa⟩
  | @insert i E hi ih =>
    have hsub : E ⊆ insert i E := subset_insert _ _
    have hii := mem_insert_self i E
    obtain ⟨g,hg,hh,hv'⟩ := ih (Disjoint.mono_left hsub hd)
      (fun _ h => hs _ (hsub h))
      (fun j h => (card_le_card (inter_subset_inter_right hsub)).trans (hm j (hsub h)))
      (fun _ h => hl _ (hsub h))
    let P := (E ∪ A) ∩ near k i
    let Q := E ∩ near k i
    have hq : Q ⊆ P := fun _ h =>
      mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp h).1,(mem_inter.mp h).2⟩
    have hp : P.card ≤ 2*k := by
      apply (card_le_card (inter_subset_right ..)).trans
      rw [near,Nat.card_Ico]
      omega
    have hmq : Q.card ≤ m := (card_le_card (inter_subset_inter_right hsub)).trans (hm i hii)
    let F := fun t => forbidden (shift σ t g) (σ t i) P Q
    have hu : (T.biUnion F).card < (L i).card := by
      apply lt_of_le_of_lt _ (hl i hii)
      apply card_biUnion_le.trans
      simpa using sum_le_sum (s:=T) (fun t _ => cost_bound (shift σ t g) (σ t i) _ _ hp hmq)
    obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card hu
    let g' (a : ℕ) := if a=i then x else g a
    have ho : i ∉ E ∪ A := fun h => (mem_union.mp h).elim hi (disjoint_left.mp hd hii)
    have he (a) (ha : a ∈ E ∪ A) : g' a = g a := ite_eq_right (ne_of_mem_of_not_mem ha ho)
    have hei : g' i = x := ite_eq_left rfl
    have ha (a) (h : a ∈ A) : g' a = f a := (he a (mem_union_right _ h)).trans (hg a h)
    refine ⟨g',ha,?_,?_⟩
    · intro a h
      rcases mem_insert.mp h with rfl|h
      · rwa [hei]
      rw [he a (mem_union_left _ h)]
      exact hh a h
    intro t ht n
    have hnew : Sidon (shift σ t g') ((E ∪ A) ∩ win k n) :=
      (hv' t ht n).agree fun a h => congrArg (· + σ t a) (he a (mem_inter.mp h).1)
    rw [insert_union]
    by_cases hw : i ∈ win k n
    · rw [insert_inter_of_mem hw]
      have hs' : ((E ∪ A) ∩ win k n) ⊆ P := fun _ h =>
        mem_inter.mpr ⟨(mem_inter.mp h).1,nearby hw (mem_inter.mp h).2⟩
      apply extend_local (G:=A ∩ win k n) (Q:=Q) (z:=σ t i) (x:=x) hnew hs'
      · intro a h hn
        exact mem_inter.mpr ⟨(mem_union.mp (mem_inter.mp h).1).resolve_left fun h' =>
          hn (mem_inter.mpr ⟨h',nearby hw (mem_inter.mp h).2⟩),(mem_inter.mp h).2⟩
      · exact congrArg (· + σ t i) hei
      · rw [forbidden_agree (F:=shift σ t g') (H:=shift σ t g) hq
          (fun a h => congrArg (· + σ t a) (he a (mem_inter.mp h).1))]
        exact fun h => hout (mem_biUnion.mpr ⟨t,ht,h⟩)
      intro a h₁ b h₂ c h₃
      unfold shift
      rw [ha _ (mem_inter.mp h₁).1,ha _ (mem_inter.mp h₂).1,ha _ (mem_inter.mp h₃).1]
      exact hs i hii x hx t ht n hw a h₁ b h₂ c h₃
    rw [insert_inter_of_notMem hw]
    exact hnew


section Code

variable {p : ℕ}

lemma code_injective (hk : k ≤ p) {a c : ℕ} (ha : a ∈ win k n)
    (hc : c ∈ win k n) (he : (a : ZMod p) = c) : a = c := by
  obtain ⟨ha,ha'⟩ := mem_Ico.mp ha
  obtain ⟨hc,hc'⟩ := mem_Ico.mp hc
  have hh : ((a-n : ℕ) : ZMod p) = (↑(c-n : ℕ)) := by
    rw [Nat.cast_sub ha,Nat.cast_sub hc,he]
  have hv := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  omega

lemma pair_code [Fact p.Prime] (hp : 2 < p) (hk : k ≤ p)
    {a b c d : ℕ} (ha : a ∈ win k n) (_hb : b ∈ win k n)
    (hc : c ∈ win k n) (hd : d ∈ win k n)
    (h : a+b = c+d) (h₂ : (a : ZMod p)^2 + (b : ZMod p)^2 = c^2 + d^2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hn : (2 : ZMod p) ≠ 0 := by
    have hh := ZMod.val_natCast_of_lt hp
    norm_num at hh
    intro he
    rw [he,ZMod.val_zero] at hh
    omega
  have h₁ : (a : ZMod p) + b = c + d := by
    rw [← Nat.cast_add,← Nat.cast_add,h]
  have hx : 2 * (((a : ZMod p)-c) * ((a : ZMod p)-d)) = 0 := by
    linear_combination h₂ + ((a : ZMod p)-b-c-d)*h₁
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hn) with hx|hx
  · have := code_injective hk ha hc (sub_eq_zero.mp hx)
    omega
  have := code_injective hk ha hd (sub_eq_zero.mp hx)
  omega

/-- Recover the pair from its index sum and the second power sum.
Different windows may use different coding primes. -/
theorem decode [Fact p.Prime] (hp : 2 < p) (hk : k ≤ p)
    (h : ∀ a ∈ A ∩ win k n, ∀ b ∈ A ∩ win k n, ∀ c ∈ A ∩ win k n, ∀ d ∈ A ∩ win k n,
      f a + f b = f c + f d →
      a+b = c+d ∧ (a : ZMod p)^2 + (b : ZMod p)^2 = c^2 + d^2) :
    Sidon f (A ∩ win k n) := by
  intro a ha b hb c hc d hd he
  obtain ⟨h₁,h₂⟩ := h a ha b hb c hc d hd he
  exact pair_code hp hk (mem_inter.mp ha).2 (mem_inter.mp hb).2
    (mem_inter.mp hc).2 (mem_inter.mp hd).2 h₁ h₂

end Code

/-- Equal unsigned distances between ordered pairs determine the same
two indices, including when the sequences have negative values. -/
theorem Sidon.distances (h : Sidon f S) {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a < b) (hcd : c < d)
    (he : (f a - f b).natAbs = (f c - f d).natAbs) : a=c ∧ b=d := by
  rcases show f a - f b = f c - f d ∨ f a - f b = f d - f c from by omega with he|he
  · have := h _ ha _ hd _ hc _ hb (by omega)
    omega
  have := h _ ha _ hc _ hd _ hb (by omega)
  omega

end WindowRulers
