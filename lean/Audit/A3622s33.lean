import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3622s33

def claim_1 : Prop :=
  ∀ (n k : ℝ), n > 0 → n ≠ 1 → k > 0 → k ≠ -2 → k ≠ -1 →
  -2 / (n * (k + 2)) + (1 / n^2) * ((k + 1) / (k + 2))^2 + (k - 1) / (n * (n - 1) * (k + 2)) =
  (1 / (n^2 * (k + 2))) * (-2 * n + 2 * k + 1 + 1 / (k + 2) + (k - 1) / (n - 1))

end Audit.A3622s33
