import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3591s53

def diffCoord (u v : ℕ → ℕ) (j : ℕ) : ℕ := if u j = v j then 0 else 1
def adjNEPS (edge : ℕ → ℕ → ℕ → Prop) (u v β : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, (β j = 0 → u j = v j) ∧ (β j = 1 → edge j (u j) (v j))
def claim_1 : Prop :=
  ∀ ν : ℕ, ∀ edge : ℕ → ℕ → ℕ → Prop, ∀ u v β : ℕ → ℕ,
    (∀ j : ℕ, j < ν → β j = 0 ∨ β j = 1) →
    (∀ j : ℕ, j < ν → edge j (u j) (u j) → False) →
      (adjNEPS edge u v β ↔ ∀ j : ℕ, j < ν → diffCoord u v j = β j) ∧
      (∃! β' : ℕ → ℕ, (∀ j : ℕ, j < ν → β' j = 0 ∨ β' j = 1) ∧
        adjNEPS edge u v β')

end Audit.A3591s53
