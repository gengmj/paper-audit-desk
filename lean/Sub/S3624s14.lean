import Mathlib
import Audit.A3624
import Audit.A3624s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3624s14

theorem solution : Audit.A3624.claim_14 ↔ Audit.A3624s14.claim_1 := by
  constructor
  · intro h r hr
    exact h r (by omega)
  · intro h r hr
    rcases Nat.eq_or_lt_of_le hr with h1 | h2
    · subst h1
      have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      simp only [pow_one, Nat.factorial_one, Nat.cast_one]
      exact (div_le_one hpos).mpr he.le
    · exact h r (by omega)

end Sub.S3624s14
