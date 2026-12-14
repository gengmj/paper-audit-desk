import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s22

def cntVal {α : Type} [Fintype α] (f : α → Fin 3) (i : Fin 3) : ℕ :=
  Fintype.card {x // f x = i}
def claim_1 : Prop :=
  Nat.card {f : (Bool × Fin 3) → Fin 3 //
      (∀ u v : Bool × Fin 3, u.1 = v.1 ∧ u.2 ≠ v.2 → f u ≠ f v) ∧
        ∀ i : Fin 3, cntVal f i = 2} = 36 ∧
  Nat.card {f : (Fin 3 × Fin 2) → Fin 3 //
      (∀ u v : Fin 3 × Fin 2, u.1 ≠ v.1 ∧ u.2 ≠ v.2 → f u ≠ f v) ∧
        ∀ i : Fin 3, cntVal f i = 2} = 24

end Audit.A3613s22
