import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s14

def claim_1 : Prop :=
  ∀ (r : ℕ), r ≥ 2 →
    ((r : ℝ) / Real.exp 1) ^ r ≤ (Nat.factorial r : ℝ)

end Audit.A3624s14
