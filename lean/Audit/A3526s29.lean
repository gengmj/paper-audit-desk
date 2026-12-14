import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s29

def productRange (r : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∏ i ∈ Finset.range r, f i

def claim_1 : Prop :=
  ∀ a b : ℝ, a > 0 → b > 0 →
    ∀ k₁ k₂ : ℕ, (k₁ : ℝ) < a → (k₂ : ℝ) < b →
      let numerator :=
        productRange k₁ (fun i => a - (i + 1)) *
        productRange k₂ (fun i => b - (i + 1))
      let denominator :=
        productRange (k₁ + k₂) (fun i => a + b - (i + 1))
      let scaledNumerator :=
        productRange k₁ (fun i =>
          a + b - (a + b) * a / (a * ((i + 1) : ℝ))) *
        productRange k₂ (fun i =>
          a + b - (a + b) * b / (b * ((i + 1) : ℝ)))
      let scaledDenominator :=
        productRange (k₁ + k₂) (fun i => a + b - (i + 1))
      numerator / denominator =
        a ^ k₁ * b ^ k₂ / (a + b) ^ (k₁ + k₂) *
          (scaledNumerator / scaledDenominator) ∧
      numerator / denominator ≤
        a ^ k₁ * b ^ k₂ / (a + b) ^ (k₁ + k₂)

end Audit.A3526s29
