import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s35

def innerVec {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i
def claim_1 : Prop :=
∀ (n m : ℕ) (y : Fin n → ℝ) (x : Fin m → Fin n → ℝ),
(∑ i, y i = 0) →
(∀ j, ∑ i, x j i = 0) →
(∀ j, ∑ i, (x j i) ^ 2 = 1) →
LinearIndependent ℝ x →
∀ (muHat ybar : ℕ → Fin n → ℝ) (gammaHat gammaBar Cval Aval : ℕ → ℝ) (betaHat : ℕ → Fin m → ℝ) (betaOLS : Fin m → ℝ) (u : ℕ → Fin n → ℝ),
(∀ k, gammaBar k = Cval k / Aval k) →
(∀ k, muHat (k + 1) = muHat k + gammaHat (k + 1) • u (k + 1)) →
(∀ k, ybar (k + 1) = muHat k + gammaBar (k + 1) • u (k + 1)) →
(∀ k, ‖u k‖ = 1) →
0 < m →
(∀ k, k + 1 < m → gammaHat (k + 1) < gammaBar (k + 1)) →
(∀ k, k + 1 < m → ‖muHat (k + 1) - muHat k‖ < ‖ybar (k + 1) - muHat k‖) →
(∀ k, k + 1 < m → muHat (k + 1) ≠ ybar (k + 1)) →
(∀ k, muHat (k + 1) - muHat k = (gammaHat (k + 1) / gammaBar (k + 1)) • (ybar (k + 1) - muHat k)) ∧
gammaHat m = gammaBar m ∧ gammaBar m = Cval m / Aval m ∧ muHat m = ybar m ∧ betaHat m = betaOLS

end Audit.A3358s35
