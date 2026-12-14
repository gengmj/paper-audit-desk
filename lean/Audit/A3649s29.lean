import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s29

def claim_1 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (μ c : ℝ),
    4 ≤ n →
    k ≤ n - 2 →
    (∃ u : Fin n, G.degree u = k + 1 ∧ ∀ v : Fin n, v ≠ u → G.degree v = k) →
    2 * G.edgeFinset.card = n * k + 1 →
    c = ((n : ℝ) * (k : ℝ) + 1) / (n : ℝ) + 1 / ((n : ℝ) * ((k : ℝ) + 3)) →
    c = (k : ℝ) + ((k : ℝ) + 4) / ((n : ℝ) * ((k : ℝ) + 3)) →
    0 ≤ Polynomial.eval μ (Matrix.charpoly (![![0, ((k : ℝ) + 1) / ((n : ℝ) - 1)], ![(k : ℝ) + 1, (k : ℝ) - ((k : ℝ) + 1) / ((n : ℝ) - 1)]] : Matrix (Fin 2) (Fin 2) ℝ)) →
    0 ≤ Polynomial.eval μ (Matrix.charpoly (![![0, ((k : ℝ) + 1) / ((n : ℝ) - 1)], ![(k : ℝ) + 1, (k : ℝ) - ((k : ℝ) + 1) / ((n : ℝ) - 1)]] : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    Polynomial.eval μ (Matrix.charpoly (![![0, ((k : ℝ) + 1) / ((n : ℝ) - 1)], ![(k : ℝ) + 1, (k : ℝ) - ((k : ℝ) + 1) / ((n : ℝ) - 1)]] : Matrix (Fin 2) (Fin 2) ℝ)) > Polynomial.eval c (Matrix.charpoly (![![0, ((k : ℝ) + 1) / ((n : ℝ) - 1)], ![(k : ℝ) + 1, (k : ℝ) - ((k : ℝ) + 1) / ((n : ℝ) - 1)]] : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    Polynomial.eval c (Matrix.charpoly (![![0, ((k : ℝ) + 1) / ((n : ℝ) - 1)], ![(k : ℝ) + 1, (k : ℝ) - ((k : ℝ) + 1) / ((n : ℝ) - 1)]] : Matrix (Fin 2) (Fin 2) ℝ)) < 0 ∧
    μ > c

end Audit.A3649s29
