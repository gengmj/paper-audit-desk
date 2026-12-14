import Mathlib
import Audit.A3572
import Audit.A3572s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3572s1

theorem solution : Audit.A3572.claim_1 ↔ Audit.A3572s1.claim_1 := by
  have hA : Audit.A3572.claim_1 := by
    unfold Audit.A3572.claim_1
    refine ⟨{0}, 0, by simp, ?_⟩
    intro m W
    ext i
    simp [Audit.A3572.reluR]
  have hB : Audit.A3572s1.claim_1 := by
    unfold Audit.A3572s1.claim_1
    refine ⟨1, {0}, 0, by simp, ?_⟩
    intro m W
    ext i
    simp
  exact ⟨fun _ => hB, fun _ => hA⟩

end Sub.S3572s1
