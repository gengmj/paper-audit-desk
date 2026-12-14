import Mathlib
import Audit.A3528
import Audit.A3528s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3528s16

theorem solution : Audit.A3528.claim_16 ↔ Audit.A3528s16.claim_1 := by
  constructor
  · intro h
    obtain ⟨_, h2⟩ := h
    have htr : (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose = 1 := Matrix.transpose_one
    have hent : ∀ i j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = 1 := by
      intro i j
      have hij : i = j := by
        rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      rw [hij]
      exact Matrix.one_apply_eq j
    have hprint : Audit.A3528.IsPrintedHadamardMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      ⟨fun i j => Or.inl (hent i j), by simp, by simp⟩
    have hdiag : Audit.A3528.HasConstantDiagonal (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      ⟨1, fun i => Matrix.one_apply_eq i⟩
    obtain ⟨m, X, hdiv, _⟩ := h2 1 1 htr hprint hdiag
    norm_num at hdiv
  · intro h
    obtain ⟨_, h2⟩ := h
    have htr : (1 : Matrix (Fin 1) (Fin 1) ℤ).transpose = 1 := Matrix.transpose_one
    have hent : ∀ i j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℤ) i j = 1 := by
      intro i j
      have hij : i = j := by
        rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      rw [hij]
      exact Matrix.one_apply_eq j
    have hprint : Audit.A3528s16.HadamardMat (1 : Matrix (Fin 1) (Fin 1) ℤ) :=
      ⟨fun i j => Or.inl (hent i j), by simp, by simp⟩
    have hdiag : Audit.A3528s16.ConstantDiagonal (1 : Matrix (Fin 1) (Fin 1) ℤ) :=
      ⟨1, fun i => Matrix.one_apply_eq i⟩
    obtain ⟨c, hc, _⟩ := h2 1 1 htr hprint hdiag
    exact absurd hc (by omega)

end Sub.S3528s16
