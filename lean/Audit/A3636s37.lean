import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s37

def claim_1 : Prop :=
  ∀ n : ℕ,
    ∃ lamE : ℕ → ℝ, ∃ lamL : ℕ → ℝ, ∃ energy : ℝ, ∃ lapEnergy : ℝ,
      (∀ i : ℕ, i < n - 1 → lamE i = 3 - (n : ℝ)) ∧
      (∀ i : ℕ, n - 1 ≤ i → i < (n - 1) + (n - 1).choose 2 → lamE i = 2) ∧
      (∀ i : ℕ, i < n - 1 → lamL i = 3 * (n : ℝ) - 7) ∧
      (∀ i : ℕ, n - 1 ≤ i → i < (n - 1) + (n - 1).choose 2 → lamL i = 2 * (n : ℝ) - 6) ∧
      energy = ((n : ℝ) - 1) * (2 * (n : ℝ) - 5) ∧
      lapEnergy = ((n : ℝ) - 1) * (2 * (n : ℝ) - 5) ∧
      energy = lapEnergy

end Audit.A3636s37
