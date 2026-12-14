import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s24

def claim_1 : Prop :=
  ∀ (hessSim smooth variance quadratic : Prop) (_ : hessSim) (_ : smooth) (_ : variance) (_ : quadratic)
    (β δ μ η σ : ℝ) (K : ℕ)
    (xi xitilde : ℕ → ℕ → ℕ → ℝ) (Egrad EgradTilde : ℕ → ℕ → ℕ → ℝ),
    η ≤ min (1 / (10 * β)) (min (1 / (22 * δ * K)) (1 / (μ * K))) →
    (μ = 0 ∨ μ ≠ 0) →
    (∀ i k r, xi i k r ≤ (1 - μ * η / 6) * xi i (k - 1) r - η / 6 * Egrad i (k - 1) r + 7 * β * η ^ 2 * σ ^ 2) ∧
    (∀ i k r, xitilde i k r ≤ (1 - μ * η / 6) * xitilde i (k - 1) r - η / 6 * EgradTilde i (k - 1) r)

end Audit.A3673s24
