import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s8

open Matrix Finset Filter Topology

def claim_1 : Prop :=
  ∀ m : ℕ, ∀ T : ℝ, 0 < T → 1 ≤ m →
    ∀ x y : ℝ,
      Real.sqrt (T / (m : ℝ)) ≤ x →
      x ≤ y →
      y ≤ Real.sqrt T →
      y + Real.sqrt (((m : ℝ) - 1) * (T - y ^ 2)) ≤
        x + Real.sqrt (((m : ℝ) - 1) * (T - x ^ 2))

end Audit.A3672s8
