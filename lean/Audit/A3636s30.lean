import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s30

def claim_1 : Prop :=
  ∀ m n r₁ r₂ : ℕ, 2 ≤ m → 2 ≤ n → r₁ ≤ m - 1 → r₂ ≤ n - 1 →
    ∃ lam : ℕ → ℕ → ℝ, ∃ energy : ℝ, ∃ extraMult : ℕ,
      (∀ i : ℕ, 1 ≤ i → i ≤ m → ∀ j : ℕ, 1 ≤ j → j ≤ n →
        lam i j = 2 - 2 * (Real.cos (Real.pi * (i : ℝ) / (m : ℝ)) +
          Real.cos (Real.pi * (j : ℝ) / (n : ℝ)))) ∧
      lam m n = 2 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ m → ∀ j : ℕ, 1 ≤ j → j ≤ n →
        (i = m ∧ j = n) ∨ lam i j < 2) ∧
      extraMult = (m - 1) * (n - 1) - 1 ∧
      energy = 2 * (∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n,
        |-1 + Real.cos (Real.pi * (i : ℝ) / (m : ℝ)) +
          Real.cos (Real.pi * (j : ℝ) / (n : ℝ))|) +
        2 * ((m : ℝ) - 1) * ((n : ℝ) - 1) - 2

end Audit.A3636s30
