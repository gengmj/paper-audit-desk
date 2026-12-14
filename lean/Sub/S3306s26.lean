import Mathlib
import Audit.A3306
import Audit.A3306s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s26

theorem solution : Audit.A3306.claim_26 ↔ Audit.A3306s26.claim_1 := by
  have hD : Audit.A3306.D3L = Complex.I * (Real.sqrt 3 : ℂ) := rfl
  have hω : Audit.A3306.omegaL = Audit.A3306s26.omegaC := by
    unfold Audit.A3306.omegaL Audit.A3306s26.omegaC
    rw [hD]
  constructor
  · intro h n x
    have hnx := h n x
    unfold Audit.A3306.filteredL Audit.A3306.complexMeanL at hnx
    have hdiv : (3 * n) / 3 + 1 = n + 1 := by
      have : 3 * n / 3 = n := Nat.mul_div_cancel_left n (by norm_num)
      omega
    rw [hdiv, Finset.sum_range_succ] at hnx
    have hzero : ((3 * n).choose (3 * n + 2) : ℂ) = 0 := by
      have : (3 * n).choose (3 * n + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
    rw [hzero] at hnx
    simp only [Nat.cast_zero, zero_mul, add_zero] at hnx
    have hsub : (3 : ℕ) - 2 = 1 := by norm_num
    rw [hsub, hω] at hnx
    simp only [pow_one, mul_one] at hnx
    exact hnx
  · intro h n x
    have hnx := h n x
    unfold Audit.A3306.filteredL Audit.A3306.complexMeanL
    have hdiv : (3 * n) / 3 + 1 = n + 1 := by
      have : 3 * n / 3 = n := Nat.mul_div_cancel_left n (by norm_num)
      omega
    rw [hdiv, Finset.sum_range_succ]
    have hzero : ((3 * n).choose (3 * n + 2) : ℂ) = 0 := by
      have : (3 * n).choose (3 * n + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
    rw [hzero]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hsub : (3 : ℕ) - 2 = 1 := by norm_num
    rw [hsub, hω]
    simp only [pow_one, mul_one]
    exact hnx

end Sub.S3306s26
