import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s13

def matrixTrace (m n : ℕ) (A : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2

def matrixNorm1 (m n : ℕ) (A : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, |A i j|

def IsMaximumEntry (m n : ℕ) (A : Fin m → Fin n → ℝ) (α : ℝ) : Prop :=
  (∀ i : Fin m, ∀ j : Fin n, A i j ≤ α) ∧
    ∃ i : Fin m, ∃ j : Fin n, A i j = α

structure SingularValues (m n : ℕ) where
  val : Fin n → ℝ
  nonnegative : ∀ i, 0 ≤ val i
  descending : ∀ i j : Fin n, i ≤ j → val j ≤ val i
  zeroTail : ∀ i : Fin n, m ≤ i.val → val i = 0

def matrixEnergy {m n : ℕ} (s : SingularValues m n) : ℝ :=
  ∑ i : Fin n, s.val i

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → m ≤ n →
    ∀ (A : Fin m → Fin n → ℝ) (α : ℝ),
      IsMaximumEntry m n A α →
      matrixNorm1 m n A < (n : ℝ) * α →
      ∀ s : SingularValues m n,
        (∑ i : Fin n, s.val i ^ 2) = matrixTrace m n A →
        matrixEnergy s ≤ Real.sqrt ((m : ℝ) * matrixTrace m n A) ∧
          Real.sqrt ((m : ℝ) * matrixTrace m n A) ≤
            Real.sqrt ((m : ℝ) * α * matrixNorm1 m n A) ∧
          Real.sqrt ((m : ℝ) * α * matrixNorm1 m n A) ≤
            Real.sqrt ((m : ℝ) * (n : ℝ)) * α ∧
          Real.sqrt ((m : ℝ) * (n : ℝ)) * α ≤
            α * ((m : ℝ) + Real.sqrt (m : ℝ)) *
              Real.sqrt (n : ℝ) / 2

end Audit.A3672s13
