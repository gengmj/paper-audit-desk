import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s12

def claim_1 : Prop :=
  ∀ (n m Δ δ k : ℕ) (μ : ℝ) (V : Type) [Fintype V] [DecidableEq V] (d : V → ℕ),
    n ≥ 4 → m ≥ 1 → Δ ≥ 1 → δ ≥ 0 →
    Δ = δ + 1 → k ≥ 1 → k ≤ n →
    Fintype.card V = n →
    (∃ (S : Finset V), S.card = k ∧
      (∀ u ∈ S, d u = Δ) ∧ (∀ u ∉ S, d u = δ)) →
    (∑ u : V, (d u : ℝ)) = 2 * (m : ℝ) →
    μ ≥ 0 →
    μ ^ 2 ≥ (1 : ℝ) / (n : ℝ) * (∑ u : V, (d u : ℝ) ^ 2) →
    (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) ^ 2 >
      2 * (m : ℝ) / ((n : ℝ) * ((m : ℝ) + (n : ℝ))) +
        1 / (4 * ((m : ℝ) + (n : ℝ)) ^ 2) →
    μ - (2 : ℝ) * (m : ℝ) / (n : ℝ) >
      1 / (2 * (m : ℝ) + 2 * (n : ℝ))

end Audit.A3649s12
