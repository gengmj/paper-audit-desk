import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s4

def Descending : List ℝ → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≥ y) ∧ Descending xs

structure HermitianMatrix where
  dimension : Nat
  eigenvalues : List ℝ
  singularValues : List ℝ
  eigenvaluesDescending : Descending eigenvalues

def claim_1 : Prop :=
  ∀ A : HermitianMatrix,
    Descending A.singularValues ∧
      A.singularValues.Perm (A.eigenvalues.map abs)

end Audit.A3672s4
