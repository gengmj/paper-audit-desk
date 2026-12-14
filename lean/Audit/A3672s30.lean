import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s30

noncomputable def adjMat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if G.Adj i j then 1 else 0

noncomputable def energyMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i)

noncomputable def graphEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  energyMat (adjMat G)

noncomputable def graphSize {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then 1 else 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (n : ℝ) / 2 ≤ graphSize G →
    (graphEnergy G ≤
      2 * graphSize G / (n : ℝ) +
        Real.sqrt (((n : ℝ) - 1) * (2 * graphSize G - (2 * graphSize G / (n : ℝ)) ^ 2)) ∧
    2 * graphSize G / (n : ℝ) +
        Real.sqrt (((n : ℝ) - 1) * (2 * graphSize G - (2 * graphSize G / (n : ℝ)) ^ 2)) ≤
      ((n : ℝ) / 2) * (1 + Real.sqrt (n : ℝ)))

end Audit.A3672s30
