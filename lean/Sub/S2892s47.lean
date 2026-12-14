import Mathlib
import Audit.A2892
import Audit.A2892s47

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s47

theorem solution : Audit.A2892.claim_47 ↔ Audit.A2892s47.claim_1 := by
  constructor
  · intro h
    exfalso
    have hfalse : ¬ Audit.A2892.claim_47 := by
      intro hh
      have h1 := hh.1 1
      have hne : ¬ (Audit.A2892.maF 20 1 = Audit.A2892.maEHscaled 23 (376740) 1 + (-298378080) * Audit.A2892.maEta 2 [1, 1, 23, 23] 1 + (397837440) * Audit.A2892.maEta 4 [2, 2, 46, 46] 1 + (397837440) * Audit.A2892.maEta 3 [1, 2, 23, 46] 1 + (99459360) * Audit.A2892.maEta 1 [1, 1, 1, 23, 23, 23, -2, -46] 1) := by decide
      exact hne h1
    exact hfalse h
  · intro h
    exfalso
    have h0 := h 0 0 0 0 0 0 (by simp)
    have h3 := h0.2.2.2.1
    simp at h3

end Sub.S2892s47
