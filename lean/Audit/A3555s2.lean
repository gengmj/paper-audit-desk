import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s2

def claim_1 : Prop :=
  ∀ (d n : ℕ) (P : Finset (Fin d → ℝ)), P.card = n →
    ∃ f : (Fin d → ℝ) → Fin (n ^ (d ^ 2)),
      ∀ x y : Fin d → ℝ, f x = f y →
        ∀ S : Finset (Fin d → ℝ), S ⊆ P → S.card = d + 1 →
          (x ∈ convexHull ℝ (S : Set (Fin d → ℝ)) ↔
            y ∈ convexHull ℝ (S : Set (Fin d → ℝ)))

end Audit.A3555s2
