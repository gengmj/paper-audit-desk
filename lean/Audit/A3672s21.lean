import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s21

def claim_1 : Prop :=
  ∃ (ε₁ ε₂ : ℕ → ℝ),
    Filter.Tendsto ε₁ Filter.atTop (nhds 0) ∧
    Filter.Tendsto ε₂ Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => (1/2 : ℝ) + ε₁ n - 1/2) Filter.atTop (nhds 0) ∧
    (∀ n : ℕ, n ≥ 1 →
      ∀ (s₁ s₂ : ℝ),
        s₁ = ((1/2 : ℝ) + ε₁ n) * (n : ℝ) →
        s₂ < ((2 * (1/2 : ℝ) + ε₂ n) * Real.sqrt (n : ℝ)) →
        s₂ = ((1 : ℝ) + ε₂ n) * Real.sqrt (n : ℝ))

end Audit.A3672s21
