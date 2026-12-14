import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3222s77

def claim_1 : Prop :=
  ∀ n : ℕ,
    ∃ lam : ℕ → ℝ,
      (∀ i : ℕ, i < n - 1 → lam i = 0) ∧
      (∀ i : ℕ, n - 1 ≤ i → i < (n - 1) + 1 → lam i = (n : ℝ) - 1) ∧
      (n - 1) + 1 = n ∨ n = 0

end Audit.A3222s77
