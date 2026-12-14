import Mathlib
import Audit.A3600
import Audit.A3600s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3600s1

theorem solution : Audit.A3600.claim_1 ↔ Audit.A3600s1.claim_1 := by
  constructor
  · intro h n v ξ h0 h1
    exact h n v ξ ⟨h0, h1⟩
  · intro h n v ξ hξ
    exact h n v ξ hξ.1 hξ.2

end Sub.S3600s1
