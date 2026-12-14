import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s14

noncomputable def rhs8 (n m : ℝ) : ℝ :=
  2 * m / (m + n) + n / (4 * (m + n) ^ 2)

noncomputable def claim_1 : Prop :=
  ∀ (n m1 m2 : ℝ),
    4 ≤ n →
    0 ≤ m1 →
    m1 ≤ m2 →
    m1 + n ≠ 0 →
    m2 + n ≠ 0 →
    rhs8 n m1 ≤ rhs8 n m2 ∧
    rhs8 n m1 = 2 - 2 * n / (m1 + n) + n / (4 * (m1 + n) ^ 2) ∧
    rhs8 n m2 = 2 - 2 * n / (m2 + n) + n / (4 * (m2 + n) ^ 2)

end Audit.A3649s14
