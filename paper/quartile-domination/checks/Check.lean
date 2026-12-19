import QuartileDomination

/-! Reader checks for Lemma 4 and Corollary 2. The inputs to the first
check are the conditional expectations and inequalities in the proof.
The final check accepts the decimal estimate as a hypothesis. -/

namespace QuartileDomination

theorem check_exception {t r w c g A₀ early late L J : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r) (hc : c ≤ 1)
    (ha : 0 ≤ A₀) (ha' : A₀ ≤ late) (ho : late ≤ early)
    (hg : g = t + (1-t)*c*(1-r))
    (hl : c * late + (w-c)*r*A₀ ≤ L)
    (hj : t*early + (1-t)*L ≤ J) :
    (g + (1-t)*r*min w c) * (t*early + (1-t)*late) ≤ J := by
  have hp := exceptional_layer hr ha ha' hl
  have hcost : c*(1-r) + r*min w c ≤ 1 := by
    linarith only [hc, mul_le_mul_of_nonneg_left (min_le_right w c) hr]
  have hsum : t * early + (1-t) * (c*(1-r) + r*min w c) * late ≤ J := by
    linarith only [hj, mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht')]
  rw [hg, show t + (1-t)*c*(1-r) + (1-t)*r*min w c =
      t + (1-t)*(c*(1-r) + r*min w c) by ring]
  exact centre ht ht' hcost ho hsum

theorem check_quartile {n m a q γ : ℕ} (hm : 2 ≤ m) (hq : 17 ≤ q)
    (hn : n ≤ 4 * (a + (q-2)*m))
    (hγ : (γ : ℝ) ≤ a + 0.17541144 * n + 6.46792824 * m) :
    γ + 1 ≤ m * (q+a) := by
  apply quartile hm hq hn
  have h : (100000000 : ℝ) * γ ≤ 100000000 * a + 17541144 * n + 646792824 * m := by
    linarith only [hγ]
  exact_mod_cast h

end QuartileDomination

#print axioms QuartileDomination.positive_layers
#print axioms QuartileDomination.exceptional_layer
#print axioms QuartileDomination.centre
#print axioms QuartileDomination.affine
#print axioms QuartileDomination.quartile
#print axioms QuartileDomination.check_exception
#print axioms QuartileDomination.check_quartile
