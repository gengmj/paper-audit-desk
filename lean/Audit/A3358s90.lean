import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s90

def innerVec {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i
def claim_1 : Prop :=
∀ (n m : ℕ) (y : Fin n → ℝ) (x : Fin m → Fin n → ℝ),
(∑ i, y i = 0) →
(∀ j, ∑ i, x j i = 0) →
(∀ j, ∑ i, (x j i) ^ 2 = 1) →
LinearIndependent ℝ x →
∀ (mu u : Fin n → ℝ) (Ahat : Finset (Fin m)),
(∑ j : Fin m, (innerVec (x j) u) ^ 2 = 1) →
Ahat.Nonempty →
∀ γ : ℝ, ∀ j : Fin m, innerVec (x j) (y - (mu + γ • u)) = innerVec (x j) (y - mu) - γ * innerVec (x j) u →
- deriv (fun γ : ℝ => ⨆ j : Fin m, |(innerVec (x j) (y - (mu + γ • u)))|) 0 = ⨅ j ∈ Ahat, |(innerVec (x j) u)|

end Audit.A3358s90
