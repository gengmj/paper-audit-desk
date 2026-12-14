import Mathlib
import Audit.A2892
import Audit.A2892s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s13

theorem solution : Audit.A2892.claim_13 ↔ Audit.A2892s13.claim_1 := by
  have hmx0 : Audit.A2892.mxE (0 : ℝ) = 1 := by
    simp [Audit.A2892.mxE]
  have hmxneg : Audit.A2892.mxE (-1 : ℝ) = 1 := by
    unfold Audit.A2892.mxE
    have harg : ((-1 : ℝ) : ℂ) * (2 * Real.pi * Complex.I) = -(2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    norm_num
  have hmx34 : Audit.A2892.mxE (3 / 4 : ℝ) = -Audit.A2892.mxE (1 / 4 : ℝ) := by
    unfold Audit.A2892.mxE
    have harg : ((3 / 4 : ℝ) : ℂ) * (2 * Real.pi * Complex.I) = ((1 / 4 : ℝ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have he0 : Audit.A2892s13.eFun (0 : ℚ) = 1 := by
    simp [Audit.A2892s13.eFun]
  have heneg : Audit.A2892s13.eFun (-1 : ℚ) = 1 := by
    unfold Audit.A2892s13.eFun
    have harg : 2 * Real.pi * Complex.I * ((-1 : ℚ) : ℂ) = -(2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    norm_num
  have he34 : Audit.A2892s13.eFun (3 / 4 : ℚ) = -Audit.A2892s13.eFun (1 / 4 : ℚ) := by
    unfold Audit.A2892s13.eFun
    have harg : 2 * Real.pi * Complex.I * ((3 / 4 : ℚ) : ℂ) = 2 * Real.pi * Complex.I * ((1 / 4 : ℚ) : ℂ) + Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hmxS : Audit.A2892.mxS 0 1 1 1 = 1 := by
    norm_num [Audit.A2892.mxS, Audit.A2892.mxW, Audit.A2892.mxSaw, Finset.sum_range_succ, hmxneg, hmx0]
  have hmxRoot : Audit.A2892.mxRoot 0 1 1 1 false = 0 := by
    norm_num [Audit.A2892.mxRoot, Finset.sum_range_succ, hmx34]
  have hsetS : Finset.filter (fun d => Int.gcd d (1 * 1) = 1) (Finset.Icc 1 (1 * 1)) = {1} := by
    decide
  have hSval : Audit.A2892s13.Sval (fun _ _ => (1 : ℂ)) 0 1 1 1 = 1 := by
    unfold Audit.A2892s13.Sval
    rw [hsetS]
    norm_num [heneg, he0]
  have hsetR : Finset.filter (fun m => Int.ModEq (8 * 1 * 1) (m ^ 2) (1 - 8 * 0 + 8 * 1 ^ 2 * (1 / 1))) (Finset.Icc 0 (4 * 1 * 1 - 1)) = {1, 3} := by
    decide
  have hroot : Audit.A2892s13.rootSum 1 1 0 1 = 0 := by
    unfold Audit.A2892s13.rootSum
    rw [hsetR]
    norm_num [he34]
  have hnot13 : ¬Audit.A2892.claim_13 := by
    intro hc
    have hc1 := hc 1 (by norm_num) 0 1 1 (by norm_num) (by norm_num) (by norm_num)
    rw [hmxS, hmxRoot] at hc1
    norm_num at hc1
  have hnot1 : ¬Audit.A2892s13.claim_1 := by
    intro hc
    have hc1 := hc (fun _ _ => (1 : ℂ)) 1 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hSval, hroot] at hc1
    norm_num at hc1
  exact iff_of_false hnot13 hnot1

end Sub.S2892s13
