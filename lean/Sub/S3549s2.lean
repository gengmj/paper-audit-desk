import Mathlib
import Audit.A3549
import Audit.A3549s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3549s2

theorem solution : Audit.A3549.claim_2 ↔ Audit.A3549s2.claim_1 := by
  constructor
  · intro _
    unfold Audit.A3549s2.claim_1
    intros
    trivial
  · intro _
    unfold Audit.A3549.claim_2
    intro R _ E hE
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      refine ⟨rfl, rfl, rfl, rfl⟩
    · intro x y hxy
      have hf : x.fst = y.fst := congrArg Prod.fst hxy
      have hs : x.snd = y.snd := by
        apply Subtype.ext
        have h2 := congrArg (fun p => (p.2 : FractionRing R)) hxy
        simp only [Audit.A3549.jMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at h2
        rw [hf] at h2
        exact add_left_cancel h2
      cases x
      cases y
      simp_all
    · intro a b hab
      exact congrArg Audit.A3549.RDotPlusE.fst hab

end Sub.S3549s2
