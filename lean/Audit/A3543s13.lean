import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s13

structure UnitRing where
  Carrier : Type
  One : Carrier
  Add : Carrier → Carrier → Carrier
  Mul : Carrier → Carrier → Carrier
  Zero : Carrier
  Neg : Carrier → Carrier
  IsRing : Prop

structure ModuleCategory (A : UnitRing) where
  Obj : Type
  Hom : Obj → Obj → Type
  IsModuleCategory : Prop

structure Recollection (A : UnitRing) where
  B : ModuleCategory A
  C : ModuleCategory A
  IsRecollement : Prop
  IsEquivalenceClass : Prop

structure RingRecollection (A S : UnitRing) where
  IdempotentElement : S.Carrier
  IsIdempotent : Prop
  IsRecollement : Prop

def RecollementByModuleCategories (A : UnitRing) (R : Recollection A) : Prop :=
  R.B.IsModuleCategory ∧ R.C.IsModuleCategory

def MoritaEquivalent (A S : UnitRing) : Prop :=
  ∃ F : Type, ∃ G : Type, F = G ∧ True

def claim_1 : Prop :=
  ∀ A : UnitRing, A.IsRing →
    ∀ R : Recollection A, R.IsRecollement →
      (RecollementByModuleCategories A R ∧
        ∃ S : UnitRing, S.IsRing →
          MoritaEquivalent A S →
          ∃ E : RingRecollection A S,
            E.IsIdempotent → E.IsRecollement) ↔
      (∃ S : UnitRing, S.IsRing →
        MoritaEquivalent A S →
        ∃ E : RingRecollection A S,
          E.IsIdempotent → E.IsRecollement)

end Audit.A3543s13
