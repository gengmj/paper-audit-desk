import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3647s20

def claim_1 : Prop :=
  ∀ (n : ℕ) (i j : ℕ) (k : ℕ),
    1 ≤ i → i < j → j ≤ n → 1 ≤ k →
    (0 : ℝ) ^ (2 * k) * (1 / 2) + (1 : ℝ) ^ (2 * k) * (1 / 2) = (1 / 4 : ℝ) ^ k

end Audit.A3647s20
