import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s12

def claim_1 : Prop :=
  ∀ (n r : ℕ), n ≥ r → r ≥ 2 →
    ((Nat.choose (n - 1) (r - 1)) - (Nat.choose (n - r - 1) (r - 1)) : ℕ) ≤
    r * Nat.choose (n - 2) (r - 2)

end Audit.A3624s12
