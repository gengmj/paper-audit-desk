import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s8

open MeasureTheory
def claim_1 : Prop :=
  ∀ (N : ℕ) (W0 : Set (ℕ → ℕ → ℝ)) (F0 : (ℕ → ℕ → ℝ) → ℝ),
    Convex ℝ W0 →
    ∃! t0 : ℕ → ℕ → ℝ,
      t0 ∈ W0 ∧ StrictConcaveOn ℝ W0 F0 ∧
      (∀ t : ℕ → ℕ → ℝ, t ∈ W0 → F0 t ≤ F0 t0) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ N → ∑ ℓ ∈ Finset.Icc 1 k, t0 k ℓ = 0

end Audit.A3546s8
