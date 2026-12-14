import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s25

def claim_1 : Prop :=
  ∀ (hessSim smooth variance quadratic : Prop) (_ : hessSim) (_ : smooth) (_ : variance) (_ : quadratic)
    (β δ μ η σ : ℝ) (K N : ℕ) (w : ℕ → ℝ)
    (gradE : ℕ → ℕ → ℝ) (Fprev Fr : ℕ → ℝ),
    η ≤ min (1 / (10 * β)) (min (1 / (21 * δ * K)) (1 / (10 * μ * K))) →
    (∀ k, w k = (1 - μ * η / 6) ^ ((1 : ℤ) - (k : ℤ))) →
    (μ = 0 ∨ μ ≠ 0) →
    ∀ r, (η / 6) * ∑ k ∈ Finset.Icc 1 K, w k * gradE r k ≤
      Fprev r - w K * Fr r + ∑ k ∈ Finset.Icc 1 K, w k * (8 * η * σ ^ 2 / N)

end Audit.A3673s25
