import Mathlib
import Audit.A2670
import Audit.A2670s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2670s3

theorem solution : Audit.A2670.claim_3 ↔ Audit.A2670s3.claim_1 := by
  have hnot1 : ¬ Audit.A2670s3.claim_1 := by
    intro h
    obtain ⟨F, hmin, hFeq⟩ := h 1 1 1 0 1 1 (fun _ _ _ => (0 : ℝ)) (fun _ _ _ => (0 : ℝ)) (fun _ => fun _ _ _ => (0 : ℝ)) (by norm_num) (by norm_num)
    have hG := hmin (fun _ _ _ => (0 : ℝ))
    rw [hFeq] at hG
    simp [Audit.A2670s3.isArgMin3, Audit.A2670s3.l1Norm3, Audit.A2670s3.inner3, Audit.A2670s3.squaredFrobenius3, Audit.A2670s3.sub3, Audit.A2670s3.add3, Audit.A2670s3.scale3, Audit.A2670s3.softThreshold3, Fin.sum_univ_one] at hG
    norm_num at hG
  have hnot3 : ¬ Audit.A2670.claim_3 := by
    intro h
    have hspec := h 1 1 1 (by norm_num) (by norm_num) (by norm_num) 1 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ => (0 : ℝ)) (fun _ _ _ _ => (0 : ℝ))
    have hG := hspec (fun _ _ _ _ => (0 : ℝ))
    dsimp only at hG
    simp [Audit.A2670.innerBlock, Audit.A2670.inner3, Audit.A2670.l1NormBlock, Audit.A2670.l1Norm3, Audit.A2670.frobNormBlock, Audit.A2670.applyBlock3, Audit.A2670.softThreshPrinted, Audit.A2670.diff3D, Audit.A2670.prevIdx, Fin.sum_univ_one, Fin.sum_univ_three] at hG
    norm_num [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)] at hG
  constructor
  · intro h
    exact absurd h hnot3
  · intro h
    exact absurd h hnot1

end Sub.S2670s3
