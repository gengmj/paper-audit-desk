import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s35

def claim_1 : Prop :=
  ∀ n k μ c : ℝ, ∀ P : ℝ → ℝ, k ≤ n - 2 → P c < 0 →
    P μ ≥ 0 ∧ 0 > P c

end Audit.A3649s35
