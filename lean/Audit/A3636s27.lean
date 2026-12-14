import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s27

def bracket (r : ℕ) : ℝ := if Even r then 0 else 1
def claim_1 : Prop :=
  ∀ (m n r1 r2 : ℕ) (lam lamL : ℕ → ℕ → ℝ) (energy energyL : ℝ),
    0 ≤ r1 → r1 ≤ m → 0 ≤ r2 → r2 ≤ n - 1 →
    (∀ i : ℕ, ∀ j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      lam i j = 2 * (Real.cos ((2 * (i : ℝ) - bracket r1) * Real.pi / (m : ℝ)) + Real.cos (2 * (j : ℝ) * Real.pi / ((n : ℝ) + 1)))) →
    (∀ i : ℕ, ∀ j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      lamL i j = 2 * (2 - Real.cos ((2 * (i : ℝ) - bracket r1) * Real.pi / (m : ℝ)) + Real.cos (2 * (j : ℝ) * Real.pi / (n : ℝ)))) →
    energy = 2 * ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n,
      |Real.cos ((2 * (i : ℝ) - bracket r1) * Real.pi / (m : ℝ)) + Real.cos (2 * (j : ℝ) * Real.pi / ((n : ℝ) + 1))| ∧
    (∀ i : ℕ, ∀ j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → ¬(i = m ∧ j = n) → 0 < lamL i j) ∧
    (Odd r1 → 0 < lamL m n) ∧
    (Even r1 → lamL m n = 0) ∧
    energyL = 2 * ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n,
      |1 - 1 / (n : ℝ) - Real.cos ((2 * (i : ℝ) - bracket r1) * Real.pi / (m : ℝ)) + Real.cos (2 * (j : ℝ) * Real.pi / (n : ℝ))|

end Audit.A3636s27
