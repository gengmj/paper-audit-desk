import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s15

def claim_1 : Prop :=
  ∀ (n m k δ : ℕ),
    n ≥ 4 → m ≥ 1 → k ≥ 1 → δ ≥ 0 →
    (k = 2 ∨ n - k = 2) →
    δ ≤ n - 3 →
    2 * m = δ * n + k →
    2 * m ≤ n ^ 2 - 2 * n - 2 →
    ¬((-4 : ℝ) / ((n : ℝ)) ^ 2 ≤
      (-4 : ℝ) / (((n : ℝ)) ^ 2 - 2) +
        1 / ((((n : ℝ)) ^ 2 - 2) ^ 2))

end Audit.A3649s15
