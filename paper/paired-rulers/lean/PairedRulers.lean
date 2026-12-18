module

public import Mathlib

@[expose] public section

/-! Counting excluded choices when the two columns have affine row sums. -/
open Finset
namespace PairedRulers

def marks (d : ℕ) := Icc 1 d

def pairs (U : Finset ℕ) := (U ×ˢ U).filter (fun a => a.1 < a.2)

def ordered (U : Finset ℕ) :=
  pairs U ∪ U.image (fun a => (a,a))

def rows (d : ℕ) (c : ℕ) := ordered ((marks d).erase c)

def links (c : ℕ) := (marks (c/2)).image fun a => (a,c-a)

lemma size_marks (d : ℕ) : (marks d).card = d := by
  rw [marks,Nat.card_Icc]
  omega

lemma mem_ordered {U : Finset ℕ} {a b : ℕ} :
    (a,b) ∈ ordered U ↔ a ∈ U ∧ b ∈ U ∧ a ≤ b := by
  simp only [ordered,pairs,mem_union,mem_filter,mem_product,mem_image,Prod.mk.injEq]
  constructor
  · rintro (⟨⟨ha,hb⟩,h⟩|⟨x,hx,rfl,rfl⟩)
    · exact ⟨ha,hb,h.le⟩
    exact ⟨hx,hx,le_rfl⟩
  rintro ⟨ha,hb,h⟩
  rcases h.eq_or_lt with he|he
  · exact Or.inr ⟨a,ha,rfl,he⟩
  exact Or.inl ⟨⟨ha,hb⟩,he⟩

lemma size_pairs (U : Finset ℕ) : (pairs U).card = U.card.choose 2 :=
  card_product_filter_lt

lemma size_ordered (U : Finset ℕ) : (ordered U).card ≤ U.card.choose 2 + U.card := by
  exact (card_union_le _ _).trans (Nat.add_le_add (size_pairs U).le card_image_le)

lemma link_subset {d c : ℕ} (hc : c ∈ marks d) : links c ⊆ rows d c := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
  have := mem_Icc.mp ha
  have := mem_Icc.mp hc
  simp only [rows,marks,mem_ordered,mem_erase,mem_Icc]
  omega

lemma size_links (c : ℕ) : (links c).card = c/2 := by
  unfold links
  rw [card_image_of_injective _ (by intro x y h;exact congrArg Prod.fst h),size_marks]

lemma sum_links (d : ℕ) : ∑ c ∈ marks d, (links c).card = d^2/4 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd : d < 2
    · interval_cases d <;> decide
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d by omega)
    have grow (k : ℕ) : ∑ c ∈ marks (k+1), (links c).card =
        (k+1)/2 + ∑ c ∈ marks k, (links c).card := by
      rw [show marks (k+1) = insert (k+1) (marks k) by ext; simp [marks];omega,
        sum_insert (by simp [marks]),size_links]
    rw [grow,grow,ih d (by omega),show (d+2)^2=d^2+4*d+4 by ring]
    omega

def base (d : ℕ) (u : ℕ → ℕ) :=
  (marks d).image u ∪ (pairs (marks d)).image (fun t => (u t.1 + u t.2)/2)

def line (u : ℕ → ℕ) (c : ℕ) (t : ℕ × ℕ) := u t.1 + u t.2 - u c

def blocks (d : ℕ) (u : ℕ → ℕ) (skip : ℕ → Finset (ℕ × ℕ)) :=
  base d u ∪ (marks d).biUnion (fun c => ((rows d c) \ skip c).image (line u c))

def noneAt (_c : ℕ) : Finset (ℕ × ℕ) := ∅

def excluded (N d : ℕ) (u v : ℕ → ℕ) :=
  blocks d u noneAt ∪ (blocks d v links).image (fun y => N-y)

lemma block_size (d : ℕ) (u : ℕ → ℕ) (skip : ℕ → Finset (ℕ × ℕ))
    (h : ∀ c ∈ marks d, skip c ⊆ rows d c) :
    (blocks d u skip).card + (∑ c ∈ marks d, (skip c).card) ≤
      d + d.choose 2 + d*((d-1).choose 2+(d-1)) := by
  have hb : (base d u).card ≤ d+d.choose 2 := by
    apply (card_union_le _ _).trans
    have hh := size_pairs (marks d)
    rw [size_marks] at hh
    exact Nat.add_le_add (card_image_le.trans_eq (size_marks d)) (card_image_le.trans_eq hh)
  unfold blocks
  apply le_trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add hb card_biUnion_le)) _)
  rw [add_assoc,← sum_add_distrib]
  apply Nat.add_le_add_left
  conv_rhs => lhs; rw [← size_marks d]
  apply sum_le_card_nsmul
  intro c hc
  have hd := size_ordered ((marks d).erase c)
  rw [card_erase_of_mem hc,size_marks] at hd
  apply (Nat.add_le_add_right card_image_le _).trans
  rw [card_sdiff_of_subset (h c hc),Nat.sub_add_cancel (card_le_card (h c hc))]
  exact hd

lemma price (N d : ℕ) (u v : ℕ → ℕ) :
    (excluded N d u v).card + d^2/4 ≤ d^3+d := by
  have hl := block_size d u noneAt (fun _ _ => empty_subset _)
  simp only [noneAt,card_empty,sum_const_zero,add_zero] at hl
  have hr := block_size d v links (fun _ => link_subset)
  rw [sum_links] at hr
  have hu : (excluded N d u v).card ≤ (blocks d u noneAt).card + (blocks d v links).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have bound : 2*(d + d.choose 2 + d*((d-1).choose 2+(d-1))) ≤ d^3+d := by
    cases d with
    | zero => decide
    | succ m =>
      rw [Nat.add_sub_cancel,Nat.choose_two_right,Nat.add_sub_cancel,Nat.choose_two_right]
      have h : m*(m-1)+m=m^2 := by cases m <;> simp; ring
      have hh := Nat.div_mul_le_self (m*(m-1)) 2
      nlinarith [Nat.div_mul_le_self ((m+1)*m) 2,
        Nat.mul_le_mul_right (m+1) hh, congrArg (fun x => (m+1)*x) h]
  omega


/-- The single-column test, including an integer midpoint whenever the sum is even. -/
def Conflict (U : Finset ℕ) (x : ℕ) : Prop :=
  x ∈ U ∨ (∃ a ∈ U, ∃ b ∈ U, 2*x = a+b) ∨
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, x+c = a+b

def EqualSums (N d : ℕ) (u v : ℕ → ℕ) : Prop :=
  ∀ a ∈ marks d, ∀ b ∈ marks d, ∀ c ∈ marks d, a+b = c →
    u a + v a + (u b + v b) = N + (u c + v c)

variable {N d x : ℕ} {u v : ℕ → ℕ}

lemma locate (h : Conflict ((marks d).image u) x) :
    x ∈ base d u ∨
    ∃ c ∈ marks d, ∃ a b, (a,b) ∈ rows d c ∧ x + u c = u a + u b := by
  rcases h with h|⟨y,hy,z,hz,he⟩|⟨y,hy,z,hz,w,hw,he⟩
  · exact Or.inl (mem_union_left _ h)
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    left
    rcases lt_trichotomy a b with hl|hl|hl
    · exact mem_union_right _ (mem_image.mpr ⟨(a,b),
        mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hl⟩,by change (u a+u b)/2=x;omega⟩)
    · subst b
      exact mem_union_left _ (mem_image.mpr ⟨a,ha,by omega⟩)
    exact mem_union_right _ (mem_image.mpr ⟨(b,a),
      mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,hl⟩,by change (u b+u a)/2=x;omega⟩)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
  by_cases hac : a=c
  · subst c
    exact Or.inl (mem_union_left _ (mem_image.mpr ⟨b,hb,by omega⟩))
  by_cases hbc : b=c
  · subst c
    exact Or.inl (mem_union_left _ (mem_image.mpr ⟨a,ha,by omega⟩))
  have ha' := mem_erase.mpr ⟨hac,ha⟩
  have hb' := mem_erase.mpr ⟨hbc,hb⟩
  right
  rcases le_total a b with hba|hba
  · exact ⟨c,hc,a,b,mem_ordered.mpr ⟨ha',hb',hba⟩,he⟩
  exact ⟨c,hc,b,a,mem_ordered.mpr ⟨hb',ha',hba⟩,by omega⟩

lemma include_line {c a b : ℕ} (hc : c ∈ marks d) (hr : (a,b) ∈ rows d c)
    (he : x + u c = u a + u b) : x ∈ blocks d u noneAt := by
  refine mem_union_right _ (mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨(a,b),
    mem_sdiff.mpr ⟨hr,by simp [noneAt]⟩,?_⟩⟩)
  change u a+u b-u c=x
  omega

lemma cover (hs : EqualSums N d u v) (hx : x < N)
    (h : Conflict ((marks d).image u) x ∨ Conflict ((marks d).image v) (N-x)) :
    x ∈ excluded N d u v := by
  rcases h with h|h
  · apply mem_union_left
    rcases locate h with hb|⟨c,hc,a,b,hr,he⟩
    · exact mem_union_left _ hb
    exact include_line hc hr he
  have hb (h : N-x ∈ blocks d v links) : x ∈ excluded N d u v :=
    mem_union_right _ (mem_image.mpr ⟨N-x,h,by omega⟩)
  rcases locate h with hy|⟨c,hc,a,b,hr,he⟩
  · exact hb (mem_union_left _ hy)
  by_cases hL : (a,b) ∈ links c
  · have hab := mem_ordered.mp hr
    have ha := (mem_erase.mp hab.1).2
    have hb' := (mem_erase.mp hab.2.1).2
    obtain ⟨j,hj,heq⟩ := mem_image.mp hL
    simp only [Prod.mk.injEq] at heq
    have := mem_Icc.mp hj
    have := hs a ha b hb' c hc (by omega)
    exact mem_union_left _ (include_line hc hr (by omega))
  apply hb
  refine mem_union_right _ (mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨(a,b),
    mem_sdiff.mpr ⟨hr,hL⟩,?_⟩⟩)
  change v a+v b-v c = N-x
  omega

theorem extend (hs : EqualSums N d u v) (A : Finset ℕ) (hb : ∀ x ∈ A, x < N)
    (hA : d^3 + d < A.card + d^2/4) :
    ∃ x ∈ A, ¬Conflict ((marks d).image u) x ∧ ¬Conflict ((marks d).image v) (N-x) := by
  have h := price N d u v
  obtain ⟨x,hx,hne⟩ := not_subset.mp (show ¬ A ⊆ excluded N d u v from
    fun ht => by have := card_le_card ht;omega)
  exact ⟨x,hx,fun hw => hne (cover hs (hb x hx) (Or.inl hw)),
    fun hw => hne (cover hs (hb x hx) (Or.inr hw))⟩

end PairedRulers
