import Mathlib
import Audit.A3624
import Audit.A3624s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3624s12

theorem solution : Audit.A3624.claim_12 ↔ Audit.A3624s12.claim_1 := by
  constructor
  · intro h n r hnr hr2
    have hba : (n - r - 1).choose (r - 1) ≤ (n - 1).choose (r - 1) :=
      Nat.choose_le_choose _ (by omega)
    rcases Nat.eq_or_lt_of_le hnr with heq | hlt
    · subst heq
      have e1 : r - r - 1 = 0 := by omega
      have e2 : (0 : ℕ).choose (r - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [e1, e2, Nat.choose_self, Nat.choose_self]
      omega
    · have h12 := h n r hr2 hlt
      have h2 : (((n - 1).choose (r - 1) - (n - r - 1).choose (r - 1) : ℕ) : ℤ) ≤
          ((r * (n - 2).choose (r - 2) : ℕ) : ℤ) := by
        rw [Nat.cast_sub hba, Nat.cast_mul]
        exact h12
      exact Nat.cast_le.mp h2
  · intro h n r hr2 hrn
    have h1 := h n r (by omega) hr2
    have hba : (n - r - 1).choose (r - 1) ≤ (n - 1).choose (r - 1) :=
      Nat.choose_le_choose _ (by omega)
    have h2 : (((n - 1).choose (r - 1) - (n - r - 1).choose (r - 1) : ℕ) : ℤ) ≤
        ((r * (n - 2).choose (r - 2) : ℕ) : ℤ) := Nat.cast_le.mpr h1
    rw [Nat.cast_sub hba, Nat.cast_mul] at h2
    exact h2

end Sub.S3624s12
