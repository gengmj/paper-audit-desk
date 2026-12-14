import Mathlib
import Audit.A3624
import Audit.A3624s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3624s16

theorem solution : Audit.A3624.claim_16 ↔ Audit.A3624s16.claim_1 := by
  have counting : ∀ (n r : ℕ) (A : Finset (Finset (Fin n))), (∀ s ∈ A, s.card = r) → ∑ x : Fin n, (A.filter (fun s => x ∈ s)).card = r * A.card := by
    intro n r A hA
    have step1 : ∑ x : Fin n, (A.filter (fun s => x ∈ s)).card = ∑ s ∈ A, s.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      simp
    rw [step1]
    calc ∑ s ∈ A, s.card = ∑ _s ∈ A, r := Finset.sum_congr rfl fun s hs => hA s hs
      _ = r * A.card := by simp [Finset.sum_const, Nat.mul_comm]
  constructor
  · intro h n r A _ _ hA
    exact counting n r A hA
  · intro h n r A hA
    exact counting n r A hA

end Sub.S3624s16
