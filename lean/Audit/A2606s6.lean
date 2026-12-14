import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2606s6

def IsTernaryMatrix {ι : Type*} (M : Matrix ι ι ℤ) : Prop :=
  ∀ a b, M a b = 1 ∨ M a b = -1 ∨ M a b = 0

def IsWeighingMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (k : ℤ) : Prop :=
  IsTernaryMatrix M ∧ M * Matrix.transpose M = k • 1

def colVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Fin n → ℤ :=
  fun a => W a i

def WPrime {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  fun p q => colVec W q.1 p.2 * colVec W p.1 q.2

def claim_1 : Prop :=
  ∀ (n k t : ℕ) (W : Matrix (Fin n) (Fin n) ℤ), t = n →
    IsWeighingMatrix W (k : ℤ) →
    IsTernaryMatrix (WPrime W) ∧ IsWeighingMatrix (WPrime W) (k : ℤ)

end Audit.A2606s6
