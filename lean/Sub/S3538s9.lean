import Mathlib
import Audit.A3538
import Audit.A3538s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3538s9

theorem solution : Audit.A3538.claim_9 ↔ Audit.A3538s9.claim_1 := by
  unfold Audit.A3538.claim_9 Audit.A3538s9.claim_1 Real.logb
  constructor
  · intro h x hx
    have h2 := h x hx
    rwa [mul_div_assoc]
  · intro h x hx
    have h2 := h x hx
    rwa [← mul_div_assoc]

end Sub.S3538s9
