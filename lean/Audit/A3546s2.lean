import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s2

open scoped BigOperators

def geometricShapeSpace (N : Nat) : Type := Fin N → ℝ

def geometricPatternSpace (N : Nat) : Type := Fin N → Fin N → ℝ

inductive GeometricRSKState (N : Nat) where
| shape : geometricShapeSpace N → GeometricRSKState N
| pattern : geometricPatternSpace N → GeometricRSKState N

structure IntertwiningOperators (N : Nat) where
  positive : (Fin N → ℝ) → (GeometricRSKState N → GeometricRSKState N)
  kernel : (Fin N → ℝ) → (GeometricRSKState N → GeometricRSKState N)
  transition : (Fin N → ℝ) → (GeometricRSKState N → GeometricRSKState N)

def claim_1 : Prop :=
  ∀ (N : Nat) (hN : 0 < N)
    (gamma : Nat → Nat → ℝ) (theta : Nat → ℝ)
    (hatTheta : Nat → ℝ)
    (operators : IntertwiningOperators N),
    (∀ i j : Nat, gamma i j = hatTheta i + theta j) ∧
    (∀ i j : Nat, 0 < gamma i j) ∧
    ∀ n : Nat, n ≥ 1 →
      operators.positive n =
        Function.comp (operators.kernel n) (operators.transition n)

end Audit.A3546s2
