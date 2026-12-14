import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s31

def brack (r : ℕ) : ℝ := if Even r then 0 else 1
def claim_1 : Prop :=
  ∀ m n r₁ r₂ : ℕ, 2 ≤ n → r₁ ≤ m → r₂ ≤ n - 1 →
    ∃ lam : ℕ → ℕ → ℝ, ∃ energy : ℝ, ∃ extraMult : ℕ,
      (∀ i : ℕ, 1 ≤ i → i ≤ m → ∀ j : ℕ, 1 ≤ j → j ≤ n →
        lam i j = 2 * (Real.cos ((2 * (i : ℝ) - brack r₁) * Real.pi / (m : ℝ)) -
          Real.cos (2 * (j : ℝ) * Real.pi / (n : ℝ)) - 1)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ m → ∀ j : ℕ, 1 ≤ j → j ≤ n →
        lam i j < 2 ∨ (i = m ∧ j = n ∧ Even r₁ ∧ lam i j = 2)) ∧
      (Even r₁ → lam m n = 2) ∧
      extraMult = m * (n - 1) ∧
      energy = 2 * (∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n,
        |1 - Real.cos ((2 * (i : ℝ) - brack r₁) * Real.pi / (m : ℝ)) +
          Real.cos (2 * (j : ℝ) * Real.pi / (n : ℝ))|) +
        2 * (m : ℝ) * ((n : ℝ) - 1)

end Audit.A3636s31
