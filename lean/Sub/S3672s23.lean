import Mathlib
import Audit.A3672
import Audit.A3672s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3672s23

set_option maxHeartbeats 30000 in
theorem solution : Audit.A3672.claim_23 ↔ Audit.A3672s23.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A3672.claim_23, Audit.A3672s23.claim_1]; rfl)
  | (simp only [Audit.A3672.claim_23, Audit.A3672s23.claim_1]; first | rfl | tauto)
  | (simp [Audit.A3672.claim_23, Audit.A3672s23.claim_1]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S3672s23
