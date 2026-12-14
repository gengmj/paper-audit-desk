import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s9

def matrixNorm1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, |A i j|

def gramTrace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

def claim_1 : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (alpha : ℝ),
    0 < m →
    m ≤ n →
    (∀ i : Fin m, ∀ j : Fin n, 0 ≤ A i j) →
    (∀ i : Fin m, ∀ j : Fin n, A i j ≤ alpha) ∧
    (∃ i₀ : Fin m, ∃ j₀ : Fin n, A i₀ j₀ = alpha) →
    matrixNorm1 A ≥ (n : ℝ) * alpha →
    Real.sqrt (gramTrace A / (m : ℝ)) ≤
      matrixNorm1 A / Real.sqrt ((m : ℝ) * (n : ℝ))

end Audit.A3672s9
