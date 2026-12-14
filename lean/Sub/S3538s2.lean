import Mathlib
import Audit.A3538
import Audit.A3538s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3538s2

theorem aux_len (n : ℕ) : Audit.A3538s2.L n = Audit.A3538.decLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      simp [Audit.A3538s2.L, Audit.A3538s2.digitLengthAux, Audit.A3538.decLen]
    | succ k =>
      have hlt : (k + 1) / 10 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
      have h1 : Audit.A3538s2.L (k + 1) = Audit.A3538s2.L ((k + 1) / 10) + 1 := by
        simp only [Audit.A3538s2.L, Audit.A3538s2.digitLengthAux]
      have h2 : Audit.A3538.decLen (k + 1) = Audit.A3538.decLen ((k + 1) / 10) + 1 := by
        show (Nat.digits 10 (k + 1)).length = (Nat.digits 10 ((k + 1) / 10)).length + 1
        rw [Nat.digits_def' (by norm_num) (Nat.succ_pos k)]
        rfl
      rw [h1, h2, ih _ hlt]

theorem solution : Audit.A3538.claim_2 ↔ Audit.A3538s2.claim_1 := by
  constructor
  · intro h m n hmn
    rw [aux_len m, aux_len n]
    exact h m n hmn
  · intro h m n hmn
    rw [← aux_len m, ← aux_len n]
    exact h m n hmn

end Sub.S3538s2
