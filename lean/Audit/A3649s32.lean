import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s32

def claim_1 : Prop :=
  ∀ n k : ℝ, k ≤ n - 2 →
    ((k - (k + 1) / (n * (k + 2))) *
      (k - (k + 1) / (n * (k + 2)) - (k - (k - 1) / (n - 1))) -
      (k - 1) ^ 2 / (n - 1) =
      - (k * (k + 1)) / (n * (k + 2)) +
        1 / n ^ 2 * ((k + 1) / (k + 2)) ^ 2 +
        (k - 1) / (n * (n - 1) * (k + 2)) + (k - 1) / n) ∧
    (- (k * (k + 1)) / (n * (k + 2)) +
        1 / n ^ 2 * ((k + 1) / (k + 2)) ^ 2 +
        (k - 1) / (n * (n - 1) * (k + 2)) + (k - 1) / n =
      - 2 / (n * (k + 2)) +
        1 / n ^ 2 * ((k + 1) / (k + 2)) ^ 2 +
        (k - 1) / (n * (n - 1) * (k + 2)))

end Audit.A3649s32
