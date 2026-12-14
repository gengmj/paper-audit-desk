import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s24

def claim_1 : Prop :=
  ∃ (ε : ℕ → ℝ),
    Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    (∀ n : ℕ, n ≥ 1 →
      let integral := (2 / Real.pi) * ∫ x in (-1 : ℝ)..(1 : ℝ), |x| * Real.sqrt (1 - x^2)
      let lhs := (n : ℝ) * (integral + ε n)
      let rhs := ((4 : ℝ) / (3 * Real.pi) + ε n) * (n : ℝ)
      lhs = rhs)

end Audit.A3672s24
