import Mathlib
import Audit.A3649
import Audit.A3649s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3649s14

theorem solution : Audit.A3649.claim_14 ↔ Audit.A3649s14.claim_1 := by
  constructor
  · intro h n m1 m2 hn h0 hle h1ne h2ne
    have e1 : Audit.A3649s14.rhs8 n m1
        = 2 - 2 * n / (m1 + n) + n / (4 * (m1 + n) ^ 2) := by
      unfold Audit.A3649s14.rhs8
      field_simp
      ring
    have e2 : Audit.A3649s14.rhs8 n m2
        = 2 - 2 * n / (m2 + n) + n / (4 * (m2 + n) ^ 2) := by
      unfold Audit.A3649s14.rhs8
      field_simp
      ring
    refine ⟨?_, e1, e2⟩
    rw [e1, e2]
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact le_of_lt (h n hn (Set.mem_Ici.mpr h0)
        (Set.mem_Ici.mpr (h0.trans hle)) hlt)
  · intro h n hn m1 hm1 m2 hm2 hlt
    rw [Set.mem_Ici] at hm1 hm2
    have hpos1 : (0 : ℝ) < m1 + n := by linarith
    have hpos2 : (0 : ℝ) < m2 + n := by linarith
    have hne1 : m1 + n ≠ 0 := ne_of_gt hpos1
    have hne2 : m2 + n ≠ 0 := ne_of_gt hpos2
    have ha4 : (4 : ℝ) ≤ m1 + n := by linarith
    have hb4 : (4 : ℝ) ≤ m2 + n := by linarith
    have key :
        (2 - 2 * n / (m2 + n) + n / (4 * (m2 + n) ^ 2))
          - (2 - 2 * n / (m1 + n) + n / (4 * (m1 + n) ^ 2))
        = n * (m2 - m1) * (8 * (m1 + n) * (m2 + n) - (m1 + n) - (m2 + n))
          / (4 * (m1 + n) ^ 2 * (m2 + n) ^ 2) := by
      field_simp
      ring
    have hfactor : 0 < 8 * (m1 + n) * (m2 + n) - (m1 + n) - (m2 + n) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ha4) (sub_nonneg.mpr hb4), hpos1, hpos2]
    have hdiff : 0 < (2 - 2 * n / (m2 + n) + n / (4 * (m2 + n) ^ 2))
        - (2 - 2 * n / (m1 + n) + n / (4 * (m1 + n) ^ 2)) := by
      rw [key]
      apply div_pos
      · exact mul_pos (mul_pos (by linarith) (sub_pos.mpr hlt)) hfactor
      · positivity
    dsimp only
    linarith

end Sub.S3649s14
