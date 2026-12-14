import Mathlib
import Audit.A3624
import Audit.A3624s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3624s13

theorem solution : Audit.A3624.claim_13 ↔ Audit.A3624s13.claim_1 := by
  constructor
  · intro h n r hr
    by_cases hrn : r ≤ n
    · exact h n r hr hrn
    · have h2 : Nat.choose (n - 1) (r - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h3 : (n - 1) * Nat.choose (n - 2) (r - 2) = 0 := by
        by_cases hn : n ≤ 1
        · have e : n - 1 = 0 := by omega
          rw [e, zero_mul]
        · have e : Nat.choose (n - 2) (r - 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [e, mul_zero]
      rw [h3, h2, mul_zero]
  · intro h n r hr hrn
    exact h n r hr

end Sub.S3624s13
