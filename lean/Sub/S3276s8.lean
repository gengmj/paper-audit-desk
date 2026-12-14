import Mathlib
import Audit.A3276
import Audit.A3276s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3276s8

theorem solution : Audit.A3276.claim_8 ↔ Audit.A3276s8.claim_1 := by
  constructor
  · intro h8
    exfalso
    have hdeg : ∃ v, Audit.A3276.deg (⊥ : SimpleGraph Unit) v = 0 := by
      refine ⟨(), ?_⟩
      simp [Audit.A3276.deg, Audit.A3276.nbIn]
    have h1 := h8 Unit (⊥ : SimpleGraph Unit) 0 (fun v => Nat.zero_le _) hdeg (Nat.zero_le 1)
    have hprop : ∃ S : Finset Unit, S.card = 0 ∧ Audit.A3276.IsolSet ((⊥ : SimpleGraph Unit)ᶜ) S := by
      refine ⟨∅, rfl, ?_⟩
      intro v hv u hu
      have hvu : v = u := Subsingleton.elim v u
      subst hvu
      simp
    have hi0 : Audit.A3276.iota ((⊥ : SimpleGraph Unit)ᶜ) = 0 := by
      classical
      unfold Audit.A3276.iota
      exact Nat.eq_zero_of_le_zero (Nat.find_min' _ hprop)
    omega
  · intro h1c
    exfalso
    have hvertex : Audit.A3276s8.vertexDeg (⊥ : SimpleGraph Unit) () = 0 := by
      simp [Audit.A3276s8.vertexDeg, Nat.card_eq_zero]
    have hmin : Audit.A3276s8.minDeg (⊥ : SimpleGraph Unit) ≤ 1 := by
      unfold Audit.A3276s8.minDeg
      have hle : sInf {d : ℕ | ∃ v : Unit, Audit.A3276s8.vertexDeg (⊥ : SimpleGraph Unit) v = d} ≤ 0 :=
        Nat.sInf_le ⟨(), hvertex⟩
      omega
    have h1 := h1c (⊥ : SimpleGraph Unit) hmin
    have hiso : Audit.A3276s8.isolationNumber ((⊥ : SimpleGraph Unit)ᶜ) = 0 := by
      unfold Audit.A3276s8.isolationNumber
      apply Nat.eq_zero_of_le_zero
      apply Nat.sInf_le
      refine ⟨∅, rfl, ?_⟩
      intro u v hu hv
      exact Or.inl (Subsingleton.elim u v)
    omega

end Sub.S3276s8
