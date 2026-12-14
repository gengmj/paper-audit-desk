import Mathlib
import Audit.A3348
import Audit.A3348s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s15

theorem solution : Audit.A3348.claim_15 ↔ Audit.A3348s15.claim_1 := by
  constructor
  · intro h F q k _ _ _ hq a b
    subst hq
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      simp [Audit.A3348s15.Nnum]
    · by_cases hk : k ≤ Fintype.card F - 1
      · have h2 := h F k a b hkpos hk
        rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase]
        exact h2
      · push_neg at hk
        have h1 : (Finset.univ.erase a).card < k := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
          exact hk
        have h0 : (Finset.univ.erase (0 : F)).card < k := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
          exact hk
        have z1 : Audit.A3348s15.Nnum (Finset.univ \ {a}) k b = 0 := by
          simp [Audit.A3348s15.Nnum, Finset.sdiff_singleton_eq_erase,
            Finset.powersetCard_eq_empty.mpr h1]
        have z0 : Audit.A3348s15.Nnum (Finset.univ \ {0}) k (b - (k : F) * a) = 0 := by
          simp [Audit.A3348s15.Nnum, Finset.sdiff_singleton_eq_erase,
            Finset.powersetCard_eq_empty.mpr h0]
        rw [z1, z0]
  · intro h F _ _ _ k a b _ hk
    have h2 := h F (Fintype.card F) k rfl a b
    rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at h2
    exact h2

end Sub.S3348s15
