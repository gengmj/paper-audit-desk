import Mathlib
import Audit.A3638
import Audit.A3638s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3638s1

theorem solution : Audit.A3638.claim_1 ↔ Audit.A3638s1.claim_1 := by
  have hA : Audit.A3638.claim_1 := by
    intro n D
    exact (Matrix.charpoly_transpose D.H).symm
  have hB : Audit.A3638s1.claim_1 := by
    intro V _ _ D
    unfold Audit.A3638s1.Hcospectral
    have hmat : Audit.A3638s1.hermitianAdj (Audit.A3638s1.converseGraph D) =
        (Audit.A3638s1.hermitianAdj D).transpose := by
      ext u v
      have hs : D.undir v u = D.undir u v := D.undir_symm v u
      by_cases h1 : D.undir u v = true <;>
        by_cases h2 : D.arc v u = true <;>
        by_cases h3 : D.arc u v = true <;>
        simp [Audit.A3638s1.hermitianAdj, Audit.A3638s1.converseGraph,
          Matrix.transpose_apply, hs, h1, h2, h3]
    rw [hmat, Matrix.charpoly_transpose]
  exact ⟨fun _ => hB, fun _ => hA⟩

end Sub.S3638s1
