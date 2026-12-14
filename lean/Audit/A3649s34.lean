import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s34

noncomputable def claim_1 : Prop :=
  ∀ (n k : ℝ),
    4 ≤ n →
    2 ≤ k →
    k ≤ n - 2 →
    1 / (n ^ 2 * (k + 2)) *
        (-2 * n + 2 * k + 1 + 1 / (k + 2) + (k - 1) / (n - 1)) <
      1 / (n ^ 2 * (k + 2)) *
        (-2 * n + 2 * (n - 2) + 1 + 1 / (1 + 2) + 1) ∧
    1 / (n ^ 2 * (k + 2)) *
        (-2 * n + 2 * (n - 2) + 1 + 1 / (1 + 2) + 1) < 0

end Audit.A3649s34
