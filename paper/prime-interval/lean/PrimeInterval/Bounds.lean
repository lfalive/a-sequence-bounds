import PrimeInterval.Test
import PrimeInterval.Segments

open Finset
open scoped Classical
noncomputable section
namespace PrimeInterval

lemma segmentLayout : OrbitPlaced segmentBits segment25 25 (2^(25-25)) := by
  rw [segmentStretch25,segmentStretch20,segmentStretch15,segmentStretch10,segmentStretch5]
  exact orbit_all (orbit_all (orbit_all (orbit_all (orbit_all (orbit_launch segmentTrim) 5
    (by decide)) 5 (by decide)) 5 (by decide)) 5 (by decide)) 5 (by decide)

theorem segmentPrime : PrimeBlock 486539264 segment25 (orbitIndex segmentBits) := by
  refine ⟨orbit_identity segmentLayout,filter_subset _ _,?_⟩
  intro i hi
  rw [show 2*i+1+486539264=2*(i+243269632)+1 by omega]
  exact orbit_prime (by decide : 1 ≤ 243269632) (by decide : 2*(33554432+243269632) ≤ 256*92*(256*92))
    segmentBlocks hi


lemma transfer {a b t n : ℕ} (ht : 0 < t) (hu : t ≤ 33554432)
    (hc : tallTest (segment25*segment25) a b t = true)
    (ha : 2 ≤ a) (he : a % 2 = 0) (hb : a+2*2^b ≤ 2^27)
    (hn : Even n) (hl : 973078528+a ≤ n) (hr : n < 973078528+a+2*2^b) :
    t ≤ (choices n).card := by
  have hs : Even (n-973078528) := by rw [Nat.even_iff] at hn ⊢;omega
  have h := cross_read (m:=n-973078528) segmentPrime segmentPrime ht hu hc ha he
    (by omega) (by omega) (by omega) hs rfl rfl
  rwa [show n-973078528+486539264+486539264=n by omega] at h

theorem central {n : ℕ} (hn : Even n) (hl : 1006632960 ≤ n) (hr : n < 1073741824) :
    100000 ≤ (choices n).card := by
  have hh := checked
  simp only [test,Bool.and_eq_true] at hh
  by_cases h : n < 1040187392
  · exact transfer (by decide) (by decide) hh.1.1.1.1 (by decide) (by decide) (by decide)
      hn hl (by omega)
  exact transfer (by decide) (by decide) hh.1.1.1.2 (by decide) (by decide) (by decide)
    hn (by omega) hr

theorem full {n : ℕ} (hn : Even n) (hl : 989855744 ≤ n) (hr : n < 1098907648) :
    22000 ≤ (choices n).card := by
  have hh := checked
  simp only [test,Bool.and_eq_true] at hh
  by_cases h : n < 1006632960
  · exact transfer (by decide) (by decide) hh.1.1.2 (by decide) (by decide) (by decide)
      hn hl (by omega)
  by_cases h' : n < 1073741824
  · exact (show 22000 ≤ 100000 by decide).trans (central hn (by omega) h')
  by_cases hg : n < 1090519040
  · exact transfer (by decide) (by decide) hh.1.2 (by decide) (by decide) (by decide)
      hn (by omega) (by omega)
  exact transfer (by decide) (by decide) hh.2 (by decide) (by decide) (by decide)
    hn (by omega) hr

end PrimeInterval
