import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s4

def claim_1 : Prop :=
  ∀ (ℓ N : ℕ) (ξ b : ℕ → ℝ),
    1 ≤ ℓ →
    ℓ ≤ N →
    (∀ k : ℕ, ℓ ≤ k → k ≤ N → 0 < ξ k) →
    (∀ k : ℕ, ℓ ≤ k → k ≤ N → 0 < b k) →
    ∃ (η' ζ b' : ℕ → ℝ),
      (∀ k : ℕ, ℓ ≤ k → k ≤ N → 0 < ζ k) ∧
      ζ ℓ = b ℓ ∧
      ∀ k : ℕ, ℓ < k → k ≤ N →
        η' k = b k * (1 + (ξ k / ξ (k - 1)) / ζ (k - 1)) ∧
        ζ k = b k * (1 + ζ (k - 1) / (ξ k / ξ (k - 1))) ∧
        b' k = ((ζ (k - 1))⁻¹ + (ξ k / ξ (k - 1))⁻¹)⁻¹

end Audit.A3546s4
