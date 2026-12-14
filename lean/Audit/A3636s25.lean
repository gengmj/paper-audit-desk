import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s25

def claim_1 : Prop :=
  ∀ (m n r1 r2 : ℕ)
    (Am : Matrix (Fin m) (Fin m) ℝ) (An : Matrix (Fin n) (Fin n) ℝ)
    (AnMisprinted : Matrix (Fin m) (Fin m) ℝ)
    (Jm11 Jmmm : Matrix (Fin m) (Fin m) ℝ) (Jn11 Jnnn : Matrix (Fin n) (Fin n) ℝ)
    (AdjGrid LapGrid : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (lam lamL : ℕ → ℕ → ℝ) (energy energyL : ℝ) (balancedGrid : Prop),
    0 ≤ r1 → r1 ≤ m - 1 → 0 ≤ r2 → r2 ≤ n - 1 →
    balancedGrid ∧
    AdjGrid = Matrix.kronecker Am (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.kronecker (1 : Matrix (Fin m) (Fin m) ℝ) An ∧
    LapGrid = 4 • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
      - Matrix.kronecker (AnMisprinted + Jm11 + Jmmm) (1 : Matrix (Fin n) (Fin n) ℝ)
      - Matrix.kronecker (1 : Matrix (Fin m) (Fin m) ℝ) (An + Jn11 + Jnnn) ∧
    (∀ i : ℕ, ∀ j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      lam i j = 2 * (Real.cos (Real.pi * (i : ℝ) / ((m : ℝ) + 1)) + Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)))) ∧
    energy = 2 * ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n,
      |Real.cos (Real.pi * (i : ℝ) / ((m : ℝ) + 1)) + Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1))| ∧
    (∀ i : ℕ, ∀ j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      lamL i j = 2 * (2 + Real.cos (Real.pi * (i : ℝ) / (m : ℝ)) + Real.cos (Real.pi * (j : ℝ) / (n : ℝ)))) ∧
    lamL m n = 0 ∧
    (∀ i : ℕ, ∀ j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → ¬(i = m ∧ j = n) → 0 < lamL i j) ∧
    ((Finset.Icc 1 m ×ˢ Finset.Icc 1 n).filter (fun p : ℕ × ℕ => lamL p.1 p.2 = 0)).card = 1 ∧
    energyL = 2 * ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n,
      |Real.cos (Real.pi * (i : ℝ) / (m : ℝ)) + Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) - 1 / (m : ℝ) - 1 / (n : ℝ)|

end Audit.A3636s25
