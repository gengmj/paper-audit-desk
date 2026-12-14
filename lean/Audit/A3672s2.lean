import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s2

open Finset Matrix
def claim_1 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ (A : Matrix (Fin m) (Fin n) ℂ) (sig : ℕ → ℝ) (En : ℝ),
      Antitone sig →
      (∀ i, 0 ≤ sig i) →
      En = ∑ i ∈ Finset.range n, sig i →
      ((∑ i ∈ Finset.range m, (sig i) ^ 2 : ℝ) : ℂ) = Matrix.trace (A * Aᴴ) →
      (Matrix.trace (A * Aᴴ) - ((sig 0) ^ 2 : ℂ) =
        ((∑ i ∈ Finset.Ico 1 m, (sig i) ^ 2 : ℝ) : ℂ)) ∧
      (∑ i ∈ Finset.Ico 1 m, (sig i) ^ 2) ≤ sig 1 * (En - sig 0)

end Audit.A3672s2
