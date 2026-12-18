import PrimeInterval.Arithmetic

open Finset
open scoped Classical
noncomputable section
namespace PrimeInterval

def Assign (I : Finset ℕ) (n : ℕ → ℕ) :=
  ∃ f g : ℕ → ℕ, (∀ i ∈ I, (f i).Prime ∧ (g i).Prime ∧ f i + g i = n i ∧
    f i ∈ Icc 486539265 553648127 ∧ g i ∈ Icc 486539265 553648127) ∧
    (I.image f ∪ I.image g).card = 2*I.card

lemma insert_pair (m : ℕ) (U : Finset ℕ) (h : 2*U.card+1 < (choices m).card) :
    ∃ p ∈ choices m, p ∉ U ∧ m-p ∉ U ∧ p ≠ m-p := by
  let E := insert (m/2) (U ∪ U.image (fun x => m-x))
  have he : E.card ≤ 2*U.card+1 := by
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  obtain ⟨p,hp,hv⟩ := not_subset.mp
    (show ¬choices m ⊆ E from fun hs => h.not_ge ((card_le_card hs).trans he))
  have ht := mem_Icc.mp (mem_filter.mp hp).2.2.2
  refine ⟨p,hp,?_,?_,?_⟩
  · exact fun h => hv (mem_insert_of_mem (mem_union_left _ h))
  · exact fun h => hv (mem_insert_of_mem (mem_union_right _
      (mem_image.mpr ⟨_,h,show m-(m-p)=p by omega⟩)))
  intro h
  exact hv (mem_insert.mpr (Or.inl (by omega)))

set_option maxRecDepth 16384 in
theorem allocate (I : Finset ℕ) (n : ℕ → ℕ)
    (h : ∀ i ∈ I, 4*I.card ≤ (choices (n i)).card) : Assign I n := by
  induction I using Finset.induction_on with
  | empty => exact ⟨id,id,by simp,by simp⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    obtain ⟨f,g,hf,hg⟩ := ih (fun j hj =>
      (show 4*S.card ≤ 4*(S.card+1) by omega).trans (h j (mem_insert_of_mem hj)))
    let U := S.image f ∪ S.image g
    have hx : U.card = 2*S.card := hg
    obtain ⟨p,hp,h1,h2,h3⟩ := insert_pair (n i) U
      (by have := h i (mem_insert_self _ _);omega)
    let q := n i-p
    let F (j : ℕ) := if j = i then p else f j
    let G (j : ℕ) := if j = i then q else g j
    have hf' (j : ℕ) (hj : j ∈ S) : F j = f j :=
      ite_eq_right (by rintro rfl;contradiction)
    have hg' (j : ℕ) (hj : j ∈ S) : G j = g j :=
      ite_eq_right (by rintro rfl;contradiction)
    refine ⟨F,G,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · obtain ⟨ha,hb,hc,hd⟩ := mem_filter.mp hp
        have := mem_Icc.mp hd
        simp only [F,G,ite_true,q]
        exact ⟨hb,hc,by omega,ha,hd⟩
      rw [hf' _ hj,hg' _ hj]
      exact hf j hj
    have hh : (insert i S).image F ∪ (insert i S).image G = insert p (insert q U) := by
      rw [image_insert,image_insert,image_congr hf',image_congr hg']
      ext x
      simp only [U,F,G,mem_insert,mem_union,ite_true]
      exact or_assoc.trans (or_congr_right or_left_comm)
    rw [hh,card_insert_of_notMem (show p ∉ insert q U by simp [h1,show p ≠ q from h3]),
      card_insert_of_notMem (show q ∉ U from h2),hx,card_insert_of_notMem hi]
    omega

end PrimeInterval
