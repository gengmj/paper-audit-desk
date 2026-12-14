import Mathlib
import Audit.A3659
import Audit.A3659s56

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3659s56

theorem solution : Audit.A3659.claim_56 ↔ Audit.A3659s56.claim_1 := by
  constructor
  · intro h
    rcases h with ⟨h₁, h₂⟩
    unfold Audit.A3659.srRounded2 at h₁ h₂
    exfalso
    linarith
  · intro h
    rcases h with ⟨F, G, hF, hG, hU⟩
    have hf := hF
    have hg := hG
    unfold Audit.A3659s56.approxTo at hf hg
    rw [abs_lt] at hf hg
    exfalso
    linarith

end Sub.S3659s56
