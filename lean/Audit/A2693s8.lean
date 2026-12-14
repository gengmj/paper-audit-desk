import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2693s8

def GAdj (n : ℕ) (u v : Fin n → Fin 4) : Prop :=
  ∃ i : Fin n, Nat.dist (u i) (v i) = 2

def DiffersInTwo (n : ℕ) (u v : Fin n → Fin 4) : Prop :=
  ∃ i j : Fin n,
    i ≠ j ∧
    u i ≠ v i ∧
    u j ≠ v j ∧
    ∀ k : Fin n, k ≠ i → k ≠ j → u k = v k

def GStarAdj (n : ℕ) (u v : Fin n → Fin 4) : Prop :=
  GAdj n u v ∧ DiffersInTwo n u v

def IsClique {α : Type} (R : α → α → Prop) (S : Set α) : Prop :=
  ∀ ⦃a b⦄, a ∈ S → b ∈ S → a ≠ b → R a b

def claim_1 : Prop :=
  ∃ S : Set (Fin 10 → Fin 4),
    Set.ncard S = 2 ^ 10 ∧ IsClique (GStarAdj 10) S

end Audit.A2693s8
