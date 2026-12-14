import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s17

structure Graph where
  order : Nat
  size : Nat
  energy : Real

def claim_1 : Prop :=
  ∀ G : Graph, G.order ≥ 1 → 2 * G.size ≥ G.order →
    G.energy ≤
      (2 * (G.size : ℝ)) / (G.order : ℝ) +
        Real.sqrt ((G.order : ℝ) - 1) *
          (2 * (G.size : ℝ) - ((2 * (G.size : ℝ)) / (G.order : ℝ)) ^ 2) ∧
    G.energy ≤
      ((G.order : ℝ) / 2) * (1 + Real.sqrt (G.order : ℝ))

end Audit.A3672s17
