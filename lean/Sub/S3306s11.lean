import Mathlib
import Audit.A3306
import Audit.A3306s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s11

theorem solution : Audit.A3306.claim_11 ↔ Audit.A3306s11.claim_1 := by
  constructor
  · intro h n k hn hk l hl
    have hl2 : l ≤ 2 := by
      have h3 := Finset.mem_range.mp hl
      omega
    have h2 := h n k l hl2
    have h3 : (Nat.choose (9 * n) (9 * k + 3 * l)) % 3
        = (Nat.choose (3 * n) (3 * k + l)) % 3 := h2
    omega
  · intro h n k l hl
    rcases lt_or_ge k n with hkn | hkn
    · have hn : n ≥ 1 := by omega
      have h2 := h n k hn hkn l (Finset.mem_range.mpr (by omega))
      show (Nat.choose (9 * n) (9 * k + 3 * l)) % 3
        = (Nat.choose (3 * n) (3 * k + l)) % 3
      omega
    · rcases eq_or_lt_of_le hkn with hnk | hnk
      · subst hnk
        rcases Nat.eq_zero_or_pos l with hl0 | hlpos
        · subst hl0
          simp [Nat.ModEq, Nat.choose_self]
        · have e1 : Nat.choose (9 * n) (9 * n + 3 * l) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          have e2 : Nat.choose (3 * n) (3 * n + l) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          simp [Nat.ModEq, e1, e2]
      · have e1 : Nat.choose (9 * n) (9 * k + 3 * l) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        have e2 : Nat.choose (3 * n) (3 * k + l) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        simp [Nat.ModEq, e1, e2]

end Sub.S3306s11
