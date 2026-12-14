import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s3

def claim_1 : Prop :=
  ∀ n : ℕ,
    Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n
      ≤ (Nat.factorial n : ℝ) ∧
    (Nat.factorial n : ℝ)
      ≤ Real.exp (1 / (12 * (n : ℝ))) * Real.sqrt (2 * Real.pi * (n : ℝ))
        * ((n : ℝ) / Real.exp 1) ^ n

end Audit.A3624s3
