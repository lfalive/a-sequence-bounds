import FreimanLists
import Mathlib.Data.Int.Interval

/-! For vectors with coordinate bounds, the number of possible
    small defects is explicitly bounded by a power of the side length. -/

open FreimanLists Finset Module

theorem box_count {k t s B : ℕ} [NeZero k]
    (U : Finset (CVec t k))
    (h : ∀ u ∈ U, ∃ (V : Submodule ℚ (QVec t)) (w z : ZMod k → ZVec t),
      finrank ℚ V ≤ s ∧ reduce k (w 1) = u ∧
      ∀ a, k • z a = w a + w 1 - w (a + 1) ∧
        (∀ i, |z a i| ≤ (B : ℤ)) ∧ liftQ (z a) ∈ V) :
    U.card ≤ (2 * B + 1)^(t*s) * k^s := by
  classical
  let I := Icc (-(B : ℤ)) (B : ℤ)
  let cast (f : Fin t → ↥I) := liftQ (fun i => (f i).val)
  let A := univ.image cast
  have mem (x : ZVec t) (hx : ∀ i, |x i| ≤ (B : ℤ)) : liftQ x ∈ A :=
    mem_image.mpr ⟨fun i => ⟨x i, mem_Icc.mpr (abs_le.mp (hx i))⟩, mem_univ _, rfl⟩
  have hz : 0 ∈ A := by simpa using mem 0 (by simp)
  have ha : A.card ≤ (2 * B + 1)^t := by
    have hI : I.card = 2 * B + 1 := by
      unfold I
      rw [Int.card_Icc]
      omega
    exact card_image_le.trans (by simp [hI])
  rw [pow_mul]
  refine le_trans (exceptional_bound (s := s) A hz U ?_)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _))
  intro u hu
  obtain ⟨V,w,z,hV,hw,hz⟩ := h u hu
  exact ⟨V,w,z,hV,hw,fun a => ⟨(hz a).1,mem _ (hz a).2.1,(hz a).2.2⟩⟩

#print axioms FreimanLists.telescope
#print axioms FreimanLists.integral_rank
#print axioms FreimanLists.residues_card
#print axioms FreimanLists.encode
#print axioms FreimanLists.exceptional_bound
#print axioms box_count

#print axioms FreimanLists.choose_active
#print axioms FreimanLists.mean_cost
#print axioms FreimanLists.choose_cells
#print axioms FreimanLists.free_labels
#print axioms FreimanLists.sidon_lists

example (A : Fin 31 → Finset ℤ) (h : ∀ i, 15650 ≤ (A i).card) :
    ∃ x : Fin 31 → ℤ, (∀ i, x i ∈ A i) ∧ ∀ i j u v, x i + x j = x u + x v →
      (i = u ∧ j = v) ∨ (i = v ∧ j = u) :=
  sidon_lists (p := 61) (by decide) A h (by decide)
