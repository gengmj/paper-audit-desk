import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s6

def claim_1 : Prop :=
  ∀ x : ℝ, |x| ≤ 1 / 2 →
    Real.exp (x - x ^ 2) ≤ 1 + x ∧
      1 + x ≤ Real.exp x

end Audit.A3624s6
