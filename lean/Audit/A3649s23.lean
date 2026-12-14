import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s23

def claim_1 : Prop :=
  ∀ n k m δ : ℕ,
    4 ≤ n ∧ 2 ≤ k ∧ k ≤ n - 2 ∧ δ + 1 ≤ n - 3 →
      2 * m = δ * n + k →
        2 * m ≤ δ * n + (n - 2) ∧
          δ * n + (n - 2) ≤ n * n - 2 * n - 2

end Audit.A3649s23
