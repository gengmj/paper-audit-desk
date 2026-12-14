import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s3

def claim_1 : Prop :=
  ∀ α θ : ℝ,
    Real.exp α + Real.exp (-α) - 2 * Real.cos θ ≤
      Real.exp (Real.sqrt (α ^ 2 + θ ^ 2))

end Audit.A3408s3
