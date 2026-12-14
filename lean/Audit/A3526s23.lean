import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s23

def claim_1 : Prop :=
  ∀ k : ℕ, k ≥ 1 → ∃ c : ℝ → ℝ,
    MonotoneOn c (Set.Icc 0 (1 / (k : ℝ))) ∧
    ContinuousOn c (Set.Icc 0 (1 / (k : ℝ)))

end Audit.A3526s23
