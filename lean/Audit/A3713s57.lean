import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s57

def claim_1 : Prop :=
  ∀ (r d : ℕ), d < r + 3 → r < d + 3

end Audit.A3713s57
