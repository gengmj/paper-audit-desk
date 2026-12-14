import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s15

structure LinearCode (F : Type) (n : Nat) where
  dimension : Nat
  minimumDistance : Nat
  weightEnumerator : Fin (n + 1) → F
  cyclic : Prop

def claim_1 : Prop :=
  ∃ C : LinearCode (ZMod 5) 124,
    C.dimension = 6 ∧
    C.minimumDistance = 80 ∧
    C.cyclic ∧
    C.weightEnumerator =
      fun i =>
        if i.val = 0 then
          1 + ((1860 : ZMod 5) ^ 80)
        else if i.val = 100 then
          (12524 : ZMod 5)
        else if i.val = 120 then
          (1240 : ZMod 5)
        else
          0

end Audit.A3473s15
