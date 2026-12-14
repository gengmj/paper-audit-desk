import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s52

def innerVec {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i
def claim_1 : Prop :=
∀ (n m : ℕ) (y : Fin n → ℝ) (x : Fin m → Fin n → ℝ),
(∑ i, y i = 0) →
(∀ j, ∑ i, x j i = 0) →
(∀ j, ∑ i, (x j i) ^ 2 = 1) →
LinearIndependent ℝ x →
∀ (Ak : ℕ → Finset (Fin m)) (betaBar betaHat : ℕ → Fin m → ℝ) (R2 : (Fin m → ℝ) → ℝ) (gammaHat gammaBar : ℕ → ℝ),
(∀ k, ∀ j, j ∉ Ak k → betaBar k j = 0 ∧ betaHat k j = 0) →
(∀ k, gammaHat k / gammaBar k ≠ 0) →
(∀ k, gammaHat k / gammaBar k ≠ 2) →
∀ k, R2 (betaBar (k + 1)) ≥ R2 (betaHat (k + 1)) ∧
R2 (betaBar (k + 1)) - R2 (betaHat (k + 1)) = ((1 - (gammaHat (k + 1) / gammaBar (k + 1)) ^ 2) / ((gammaHat (k + 1) / gammaBar (k + 1)) * (2 - gammaHat (k + 1) / gammaBar (k + 1)))) * (R2 (betaHat (k + 1)) - R2 (betaHat k))

end Audit.A3358s52
