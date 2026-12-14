import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s22

noncomputable def graphEnergy {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  let A := G.adjMatrix ℝ
  let h : (A * Matrix.conjTranspose A).IsHermitian :=
    Matrix.isHermitian_mul_conjTranspose_self A
  ∑ i, |h.eigenvalues i|

def AlmostAllGraphs (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  Filter.Tendsto
    (fun n : ℕ => (Nat.card {G // P n G} : ℝ) /
      (Nat.card (SimpleGraph (Fin n)) : ℝ))
    Filter.atTop
    (nhds 1)

def claim_1 : Prop :=
  ∃ e1 e2 e3 e4 e5 : ℕ → ℝ,
    Filter.Tendsto e1 Filter.atTop (nhds 0) ∧
    Filter.Tendsto e2 Filter.atTop (nhds 0) ∧
    Filter.Tendsto e3 Filter.atTop (nhds 0) ∧
    Filter.Tendsto e4 Filter.atTop (nhds 0) ∧
    Filter.Tendsto e5 Filter.atTop (nhds 0) ∧
    AlmostAllGraphs (fun n G =>
      ((1 / 2 + e1 n) * (n : ℝ) ^ (3 / 2 : ℝ) > graphEnergy G ∧
       graphEnergy G > (1 / 2 + e2 n) * (n : ℝ) +
         ((1 / 4 + e3 n) * (n : ℝ) ^ 2) /
           ((1 + e4 n) * (n : ℝ) ^ (1 / 2 : ℝ)) ∧
       (1 / 2 + e2 n) * (n : ℝ) +
         ((1 / 4 + e3 n) * (n : ℝ) ^ 2) /
           ((1 + e4 n) * (n : ℝ) ^ (1 / 2 : ℝ)) =
         (1 / 4 + e5 n) * (n : ℝ) ^ (3 / 2 : ℝ)))

end Audit.A3672s22
