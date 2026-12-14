import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s25

def claim_1 : Prop :=
  ∃ (ε : ℕ → ℝ),
    Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    (∀ n : ℕ, n ≥ 1 →
      ∀ (E : ℝ),
        E = ((4 : ℝ) / (3 * Real.pi) + ε n) * (n : ℝ) ^ (3/2 : ℝ) →
        True)

end Audit.A3672s25
