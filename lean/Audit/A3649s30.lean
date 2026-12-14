import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s30

def claim_1 : Prop :=
  ∀ (n m μ k : ℝ), n ≥ 4 → k ≥ 2 → k ≤ n - 2 → 2 * m = n * k - 1 →
    (μ - 2 * m / n > 1 / (n * k + 2 * n)) ↔
    (μ > (n * k - 1) / n + 1 / (n * (k + 3)))

end Audit.A3649s30
