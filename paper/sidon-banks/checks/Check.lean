import SidonBanks

/- Restate the input, the counting convention and one of the simultaneous
   estimates without using the definitions from the proof. -/
open Finset Real Filter
open scoped Classical
noncomputable section

private def solutions (n k : ℕ) :=
  ((range (n+1)).filter fun p => p.Prime ∧ (n-p).Prime).filter (· ≤ 2^k)

private def good (C k : ℕ) :=
  (Icc 1 (2^(2*k))).filter fun n => 2^k ≤ C*k^2*(solutions n k).card

private def anchors (A : Set ℕ) (n : ℕ) (H : ℝ) :=
  (((range (n+1)).filter fun p => p.Prime ∧ (n-p).Prime).filter
    fun p => p ∈ A ∧ n-p ∉ A).filter (fun (p : ℕ) => (p:ℝ) ≤ H)

private def baseCount (n : ℕ) := Nat.clog 2 (Nat.clog 2 n/2+2)

example {C : ℕ} {D e : ℝ} (hC : 0 < C)
    (input : ∀ k X : ℕ, 2^k ≤ X → X ≤ 2^(2*k) →
      ((((Ioc (X/2) X).filter Even \ good C k).card):ℝ)*2^k ≤
      D*X*(Real.sqrt X*(Real.log X+2)^3))
    (he : 0 < e) (hu : e ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ ∃ A : Set ℕ,
      (∀ p ∈ A, Nat.Prime p) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d) ∧
      (∀ m : ℕ, ((range m).filter (· ∈ A)).card ≤ K*(Nat.clog 2 m)^2) ∧
      ∃ B : ℝ, 1 ≤ B ∧ ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ X : ℕ, 1 ≤ X →
        ∀ s : ℕ, (↑(((Icc 1 X).filter Even).filter (fun n =>
          (anchors A n ((n:ℝ)^θ)).card < baseCount n+s)).card : ℝ) * (X:ℝ)^θ ≤
            2^s * (8*B*X*(Real.sqrt X*(Real.log X+2)^3*(Real.log X+2)^e)) := by
  obtain ⟨K,hK,A,ha,B,hb,h⟩ := SidonBanks.transfer hC input he hu
  exact ⟨K,hK,A,ha.1,ha.2.1,ha.2.2,B,hb,fun θ hθ hθ' X hx => (h.2.2.1 θ hθ hθ' X hx).2⟩

#print axioms SidonBanks.transfer
#print axioms SidonBanks.harmonic_rank
#print axioms SidonBanks.at_power
#print axioms SidonBanks.total_log
