import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s50

noncomputable def claim_1 : Prop :=
  ∀ (n k l Δ μ : ℝ),
    0 ≤ k →
    k ≤ l →
    l ≤ Δ →
    μ ≤ min Δ ((k - l + 1 +
        Real.sqrt ((k - l + 1) ^ 2 + 4 * l * (n - 1))) / 2) →
    μ ≤ (k - l +
        Real.sqrt ((k - l) ^ 2 + 4 * Δ + 4 * l * (n - 1))) / 2

end Audit.A3649s50
