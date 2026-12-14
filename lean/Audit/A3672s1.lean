import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s1

structure MatrixData (m n : Nat) where
  entries : Fin m → Fin n → ℝ
  singularValues : Fin m → ℝ
  energy : ℝ
  traceProduct : ℝ
  normOne : ℝ
  maxEntry : ℝ
  nonnegative : ∀ i j, 0 ≤ entries i j
  singularValues_nonnegative : ∀ i, 0 ≤ singularValues i
  energy_eq : energy = ∑ i : Fin m, singularValues i
  normOne_eq : normOne = ∑ i : Fin m, ∑ j : Fin n, |entries i j|
  max_upper : ∀ i j, entries i j ≤ maxEntry
  max_attained : ∃ i j, entries i j = maxEntry

def claim_1 : Prop :=
  ∀ (m n : Nat), 2 ≤ m → 2 ≤ n →
    ∀ A : MatrixData m n,
      A.traceProduct = ∑ i : Fin m, A.singularValues i ^ 2

end Audit.A3672s1
