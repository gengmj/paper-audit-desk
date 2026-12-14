import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s5

noncomputable def IsOneBoundedMultiplicative (f : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, ‖f n‖ ≤ 1) ∧ ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n
noncomputable def Sset (X : ℝ) (P Q : ℕ → ℝ) (J : ℕ) : Set ℕ :=
  {n | X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j → j ≤ J →
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j}
noncomputable def distSq (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * (starRingEnd ℂ) (g p)).re) / (p : ℝ)
noncomputable def powIt (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * Complex.log (n : ℂ))
noncomputable def Mval (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  sInf {y | ∃ t : ℝ, |t| ≤ X ∧ y = distSq f (fun n => powIt n t) X}
noncomputable def shortSum (f : ℕ → ℂ) (S : Set ℕ) (x h : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator f n
noncomputable def intervalCond (η X X0 : ℝ) (P Q : ℕ → ℝ) (J : ℕ) : Prop :=
  Real.sqrt X ≤ X0 ∧ X0 ≤ X ∧ Q 1 ≤ Real.exp (Real.sqrt (Real.log X0)) ∧
  (∀ j : ℕ, 2 ≤ j → Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1)
    ≤ η / (4 * (j : ℝ) ^ 2)) ∧
  (∀ j : ℕ, 2 ≤ j → η / (j : ℝ) ^ 2 * Real.log (P j)
    ≥ 8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ)) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ J → Q j ≤ Real.exp (Real.sqrt (Real.log X0))) ∧
  (∀ j : ℕ, J < j → ¬ Q j ≤ Real.exp (Real.sqrt (Real.log X0)))
noncomputable def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ Xη : ℝ,
    ∀ (X X0 h : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (f : ℕ → ℂ),
      IsOneBoundedMultiplicative f → intervalCond η X X0 P Q J →
      1 ≤ P 1 → Q 1 ≤ h → Xη < X → 3 ≤ h →
      (∫ x in X..(2 * X), ‖((h : ℂ))⁻¹ * shortSum f (Sset X P Q J) x h‖ ^ 2) / X ≤
        C * (Real.exp (-Mval f X) * Mval f X +
          (Real.log h) ^ ((1 : ℝ) / 3) / (P 1) ^ ((1 : ℝ) / 6 - η) +
          1 / (Real.log X) ^ ((1 : ℝ) / 50))

end Audit.A3408s5
