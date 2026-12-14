import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s1

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (μ : ℝ), 0 < μ →
  ∀ (F : ℝ → ℝ), (∀ t : ℝ, 1 ≤ t → F t = 1 - Real.exp (-μ * (t - 1))) →
  ∀ (Algorithm : Type), Nonempty Algorithm →
  ∀ (averageRuntime : Algorithm → ℝ), ∀ a : Algorithm,
  (1 : ℝ) / (n : ℝ) ≤ averageRuntime a

end Audit.A3608s1
