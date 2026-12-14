import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s23

def cntVal {α : Type} [Fintype α] (f : α → Fin 3) (i : Fin 3) : ℕ :=
  Fintype.card {x // f x = i}
def claim_1 : Prop :=
  ∀ ℓ : ℕ, 5 ≤ ℓ →
    ∃ f : {φ : (Fin (2 * ℓ) × Fin 3) → Fin 3 //
        ∀ u v : Fin (2 * ℓ) × Fin 3, u.1 = v.1 ∧ u.2 ≠ v.2 → φ u ≠ φ v} →
      {ψ : (Fin ℓ × Fin 3 × Fin 2) → Fin 3 //
        ∀ u v : Fin ℓ × Fin 3 × Fin 2,
          u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 ≠ v.2.2 → ψ u ≠ ψ v},
      Function.Injective f ∧
      ∀ φ : {φ : (Fin (2 * ℓ) × Fin 3) → Fin 3 //
          ∀ u v : Fin (2 * ℓ) × Fin 3, u.1 = v.1 ∧ u.2 ≠ v.2 → φ u ≠ φ v},
        ∀ i : Fin 3, cntVal (f φ).1 i = cntVal φ.1 i

end Audit.A3613s23
