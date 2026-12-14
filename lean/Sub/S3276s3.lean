import Mathlib
import Audit.A3276
import Audit.A3276s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3276s3

theorem solution : Audit.A3276.claim_3 ↔ Audit.A3276s3.claim_1 := by
  apply iff_of_false Audit.A3276.refute_claim_3
  intro h
  have h1 := (h 2 1 (by norm_num) (by norm_num)).2
  have hiso : Audit.A3276s3.IsIsolatingK 1 (⊤ : SimpleGraph (Fin 2)) ∅ := by
    intro v _ _
    have hsub : {w : Fin 2 | (⊤ : SimpleGraph (Fin 2)).Adj v w ∧ w ∉ (∅ : Finset (Fin 2)) ∧ ∀ u ∈ (∅ : Finset (Fin 2)), ¬ (⊤ : SimpleGraph (Fin 2)).Adj u w} ⊆ ↑(Finset.univ.erase v) := by
      intro w hw
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Ne.symm ((SimpleGraph.top_adj v w).mp hw.1), Finset.mem_univ w⟩)
    calc Set.ncard {w : Fin 2 | (⊤ : SimpleGraph (Fin 2)).Adj v w ∧ w ∉ (∅ : Finset (Fin 2)) ∧ ∀ u ∈ (∅ : Finset (Fin 2)), ¬ (⊤ : SimpleGraph (Fin 2)).Adj u w} ≤ ((Finset.univ.erase v : Finset (Fin 2)) : Set (Fin 2)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.univ.erase v).card := by simp
      _ = 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hle : Audit.A3276s3.iotaK 1 (⊤ : SimpleGraph (Fin 2)) ≤ 0 := by
    unfold Audit.A3276s3.iotaK
    apply Nat.sInf_le
    exact ⟨∅, hiso, rfl⟩
  omega

end Sub.S3276s3
