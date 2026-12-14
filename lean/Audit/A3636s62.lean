import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s62

structure LineSignatureData where
  Graph : Type
  Bipartite : Prop
  MaximumDegreeAtMostTwo : Prop
  PositiveEqualsUnsigned : Prop
  NegativeEqualsUnsigned : Prop
  LaplacianEqualsSignless : Prop

def claim_1 : Prop :=
  ∀ D : LineSignatureData,
    (¬ (D.Bipartite ∧ D.MaximumDegreeAtMostTwo) →
      ¬ D.PositiveEqualsUnsigned) ∧
    D.NegativeEqualsUnsigned ∧
    D.LaplacianEqualsSignless

end Audit.A3636s62
