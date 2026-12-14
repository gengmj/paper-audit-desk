import Mathlib
import Audit.A3624
import Audit.A3624s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3624s4

theorem solution : Audit.A3624.claim_4 ↔ Audit.A3624s4.claim_1 := by
  constructor
  · intro h n r
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      simp
    · exact h n r hr
  · intro h n r _
    exact h n r

end Sub.S3624s4
