import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s13

def claim_1 : Prop :=
  ∀ (n r : ℕ), r ≥ 2 →
    ((n - 1 : ℕ) : ℕ) * Nat.choose (n - 2) (r - 2) =
    ((r - 1 : ℕ) : ℕ) * Nat.choose (n - 1) (r - 1)

end Audit.A3624s13
