import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s3

def LowerLambertW (x : ℝ) : Prop :=
  ∃ t : ℝ, t ≤ -1 ∧ t * Real.exp t = x

def MDSExpectedRuntime (μ n k E : ℝ) : Prop :=
  0 < μ ∧ 0 < k ∧ k < n ∧
    μ * k * E = μ * k + Real.log n - Real.log (n - k)

def claim_1 : Prop :=
  ∀ μ : ℝ, ∀ n : ℕ, 0 < μ → 0 < n →
    ∃ k : ℕ, ∃ t : ℝ, ∃ E : ℝ, ∃ γ : ℝ, ∃ T : ℝ,
      1 ≤ k ∧ k < n ∧
      LowerLambertW (-Real.exp (-μ - 1)) ∧
      t ≤ -1 ∧ t * Real.exp t = -Real.exp (-μ - 1) ∧
      (∀ u : ℝ, u ≤ -1 → u * Real.exp u = -Real.exp (-μ - 1) → u = t) ∧
      n * t * (k : ℝ) = n * (t + 1) ∧
      MDSExpectedRuntime μ (n : ℝ) (k : ℝ) E ∧
      (∀ j : ℕ, 1 ≤ j → j < n →
        MDSExpectedRuntime μ (n : ℝ) (j : ℝ) E →
        ∀ E' : ℝ, MDSExpectedRuntime μ (n : ℝ) (j : ℝ) E' → E' ≥ E) ∧
      μ * γ = t ∧
      μ * (n : ℝ) * T = t ∧
      (n : ℝ) * T = γ

end Audit.A3608s3
