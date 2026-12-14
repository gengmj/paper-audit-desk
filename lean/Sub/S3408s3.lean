import Mathlib
import Audit.A3408
import Audit.A3408s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3408s3

theorem solution : Audit.A3408.claim_3 ↔ Audit.A3408s3.claim_1 := by
  constructor <;> intro h α θ
  · exact h α θ
  · exact h α θ

end Sub.S3408s3
