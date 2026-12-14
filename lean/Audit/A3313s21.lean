import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3313s21

structure RegularLineData where
  n : ℤ
  m : ℤ
  k : ℤ
  AverageDegreeSigma : ℤ
  AverageDegreeLine : ℤ

def claim_1 : Prop :=
  ∀ D : RegularLineData,
    D.AverageDegreeSigma = D.k ∧
    D.AverageDegreeLine = 2 * (D.k - 1) →
      D.m = (2 * (D.k - 1) * D.n) / 2 ∧
      D.m - D.n = (D.k - 2) * D.n

end Audit.A3313s21
