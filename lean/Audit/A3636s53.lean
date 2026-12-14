import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s53

def diffVec {ν : ℕ} {V : Fin ν → Type} [∀ i, DecidableEq (V i)]
    (u v : ∀ i, V i) : Fin ν → ℕ :=
  fun j => if u j = v j then 0 else 1

def NEPSAdj {ν : ℕ} {V : Fin ν → Type}
    (Adj : ∀ i, V i → V i → Prop) (β : Fin ν → ℕ)
    (u v : ∀ i, V i) : Prop :=
  ∀ j, (β j = 0 → u j = v j) ∧ (β j = 1 → Adj j (u j) (v j))

def claim_1 : Prop :=
  ∀ (ν : ℕ) (V : Fin ν → Type) [∀ i, DecidableEq (V i)]
    (Adj : ∀ i, V i → V i → Prop)
    (hsym : ∀ i a b, Adj i a b → Adj i b a)
    (hirr : ∀ i a, ¬ Adj i a a)
    (β : Fin ν → ℕ) (hβ : ∀ j, β j = 0 ∨ β j = 1)
    (u v : ∀ i, V i),
    (NEPSAdj Adj β u v ↔ ((∀ j, diffVec u v j = β j) ∧ diffVec u v = β))
      ∧ (∃! γ : Fin ν → ℕ,
          (∀ j, γ j = 0 ∨ γ j = 1) ∧ NEPSAdj Adj γ u v)

end Audit.A3636s53
