import Mathlib
import Audit.A2606
import Audit.A2606s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2606s11

theorem solution : Audit.A2606.claim_11 ↔ Audit.A2606s11.claim_1 := by
  have hW : Audit.A2606s11.IsWeighingMatrix 1
      (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    refine ⟨?_, by simp⟩
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      exact Or.inl rfl
    · rw [Matrix.one_apply_ne hij]
      exact Or.inr (Or.inr rfl)
  have hM : (fun i j => (Real.sqrt (((1 : ℕ) : ℝ)))⁻¹ *
        (((1 : Matrix (Fin 2) (Fin 2) ℤ) *
          (1 : Matrix (Fin 2) (Fin 2) ℤ).transpose) i j : ℝ)) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    have hp : (1 : Matrix (Fin 2) (Fin 2) ℤ) *
        (1 : Matrix (Fin 2) (Fin 2) ℤ).transpose =
        (1 : Matrix (Fin 2) (Fin 2) ℤ) := by simp
    simp only [hp]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  have hreal : Audit.A2606s11.IsRealWeighingMatrix 1
      (fun i j => (Real.sqrt (((1 : ℕ) : ℝ)))⁻¹ *
        (((1 : Matrix (Fin 2) (Fin 2) ℤ) *
          (1 : Matrix (Fin 2) (Fin 2) ℤ).transpose) i j : ℝ)) := by
    rw [hM]
    refine ⟨?_, by simp⟩
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      exact Or.inl rfl
    · rw [Matrix.one_apply_ne hij]
      exact Or.inr (Or.inr rfl)
  have hex : ∃ W : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ,
      Audit.A2606s11.AreMutuallyUnbiased 1 W :=
    ⟨fun _ => 1, fun _ => hW, fun _ _ _ => ⟨hW, hW, hreal⟩⟩
  have hnot : ¬ Audit.A2606s11.claim_1 := by
    intro h
    have hb := h 2 2 1 (by norm_num) (by norm_num) (by norm_num) hex
    have hb1 := hb.1
    norm_num at hb1
  exact ⟨fun hh => absurd hh Audit.A2606.refute_claim_11,
    fun hh => absurd hh hnot⟩

end Sub.S2606s11
