import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s24

def adjTwoDouble (u v : Bool × Fin 3 × Fin 2) : Prop :=
  u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 ≠ v.2.2
def adjThreeK22 (u v : Fin 3 × (Fin 2 ⊕ Fin 2)) : Prop :=
  u.1 = v.1 ∧ ((∃ a b : Fin 2, u.2 = Sum.inl a ∧ v.2 = Sum.inr b) ∨
    (∃ a b : Fin 2, u.2 = Sum.inr a ∧ v.2 = Sum.inl b))
def claim_1 : Prop :=
  ((∃ S T : Finset (Bool × Fin 3 × Fin 2), S ≠ T ∧
      (∀ u ∈ S, ∀ v ∈ S, ¬ adjTwoDouble u v) ∧
      (∀ u ∈ T, ∀ v ∈ T, ¬ adjTwoDouble u v) ∧
      (S.filter (fun v => v.2.2 = 0)).card = 3 ∧
      (S.filter (fun v => v.2.2 = 1)).card = 3 ∧
      (T.filter (fun v => v.2.2 = 0)).card = 3 ∧
      (T.filter (fun v => v.2.2 = 1)).card = 3) ∧
   ¬ ∃ S : Finset (Fin 3 × (Fin 2 ⊕ Fin 2)),
      (∀ u ∈ S, ∀ v ∈ S, ¬ adjThreeK22 u v) ∧
      (S.filter (fun v => v.2.isLeft = true)).card = 3 ∧
      (S.filter (fun v => v.2.isRight = true)).card = 3)

end Audit.A3613s24
