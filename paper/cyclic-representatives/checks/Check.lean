import CyclicRepresentatives

/-! A reader's version over the integers with a genuine bijection. -/

open Finset

theorem onto_cyclic (A : Finset ℤ) (k d T : ℕ) [NeZero k]
    (h₁ : k*(T-1)^(2^d) < (2^d*k)^(2^d))
    (h₂ : (2^d*k-T)*(2*(3^d*k)-1) < T*A.card) :
    ∃ B ⊆ A, ∃ f : ↥B ≃ ZMod k,
      ∀ x y u v : ↥B, (x : ℤ) + y = (u : ℤ) + v →
        f x + f y = f u + f v := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne _)
  let t : ℤ := ↑(A.sup Int.natAbs : ℕ)
  let toNat (x : ℤ) := (x+t).toNat
  let back (n : ℕ) : ℤ := n-t
  have ha (x) (hx : x ∈ A) : back (toNat x) = x := by
    have hh : x.natAbs ≤ A.sup Int.natAbs := le_sup hx
    unfold back toNat t
    omega
  have hi : Set.InjOn toNat ↑A := fun x hx y hy e =>
    (ha x hx).symm.trans ((congrArg back e).trans (ha y hy))
  have hc := card_image_iff.mpr hi
  obtain ⟨g,hg⟩ := CyclicRepresentatives.binary_rows (A:=A.image toNat) (n:=d)
    hk h₁ (by rwa [hc])
  let a (i : ZMod k) := back (g i.val)
  let B := univ.image a
  let e (i : ZMod k) : ↥B := ⟨a i,mem_image_of_mem _ (mem_univ _)⟩
  have he : Function.Bijective e := by
    constructor
    · intro i j h
      have h' : back (g i.val)=back (g j.val) := congrArg Subtype.val h
      have eq := CyclicRepresentatives.distinct hg i.val_lt j.val_lt
        (by unfold back at h';omega)
      exact ZMod.val_injective _ eq
    intro x
    obtain ⟨i,_,hu⟩ := mem_image.mp x.property
    exact ⟨i,Subtype.ext hu⟩
  let E := Equiv.ofBijective e he
  refine ⟨B,?_,E.symm,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,h⟩ := mem_image.mp (hg.1 i.val i.val_lt)
    unfold a
    rwa [← h,ha y hy]
  intro x y u v hs
  obtain ⟨i,rfl⟩ := E.surjective x
  obtain ⟨j,rfl⟩ := E.surjective y
  obtain ⟨r,rfl⟩ := E.surjective u
  obtain ⟨s,rfl⟩ := E.surjective v
  change back (g i.val) + back (g j.val) = back (g r.val) + back (g s.val) at hs
  have hm := hg.2 i.val i.val_lt j.val j.val_lt r.val r.val_lt s.val s.val_lt
    (by unfold back at hs;omega)
  have hh := (ZMod.natCast_eq_natCast_iff _ _ k).mpr hm
  simpa only [Equiv.symm_apply_apply,Nat.cast_add,ZMod.natCast_zmod_val] using hh

#print axioms CyclicRepresentatives.from_template
#print axioms CyclicRepresentatives.from_sidon
#print axioms CyclicRepresentatives.binary_bound
#print axioms CyclicRepresentatives.binary_rows
#print axioms CyclicRepresentatives.at_31
#print axioms onto_cyclic
