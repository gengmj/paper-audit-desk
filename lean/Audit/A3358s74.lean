import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s74

open Finset
def claim_1 : Prop :=
  ∀ (m : ℕ) (A A10 : Finset (Fin m)) (Chat Aval Lval dS dT : ℝ)
    (d s w : Fin m → ℝ),
    A ⊆ A10 →
    (0 ≤ Aval) →
    (Aval ≤ Lval) →
    (dS = -2 * Chat * dT + (Lval ^ 2) * (dT ^ 2)) →
    ((∀ j ∈ A, d j = s j * w j) → (∀ j ∉ A, d j = 0) → Lval = Aval) →
    dS ≥ -2 * Chat * dT + (Aval ^ 2) * (dT ^ 2) ∧
    ((∀ j ∈ A, d j = s j * w j) → (∀ j ∉ A, d j = 0) →
      dS = -2 * Chat * dT + (Aval ^ 2) * (dT ^ 2))

end Audit.A3358s74
