import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s27

def claim_1 : Prop :=
  ∀ n k m μ Δ c : ℝ, 4 ≤ n → k ≤ n - 2 → Δ = k + 1 →
    c = (n * k + 1) / n + 1 / (n * (k + 3)) →
    c = k + (k + 4) / (n * (k + 3)) →
    2 * m = n * k + 1 →
    ((μ - 2 * m / n > 1 / (n * Δ + 2 * n)) ↔ μ > c)

end Audit.A3649s27
