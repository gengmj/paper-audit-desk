import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s6

def claim_1 : Prop :=
  ∀ (N n : ℕ) (θ : Fin N → ℝ) (γ : ℕ → Fin N → ℝ)
    (P : (Fin N → ℝ) → MeasureTheory.Measure (Fin N → ℝ))
    (Λ : (Fin N → ℝ) → MeasureTheory.Measure (Fin (N - 1) → ℝ))
    (R : ((Fin (N - 1) → ℝ) × (Fin N → ℝ)) →
      MeasureTheory.Measure ((Fin (N - 1) → ℝ) × (Fin N → ℝ))),
    1 ≤ N →
    1 ≤ n →
    ∀ y : Fin N → ℝ, (∀ i : Fin N, 0 < y i) →
      ((P y).bind fun zN => (Λ zN).map fun zNm1 => (zNm1, zN)) =
        (Λ y).bind fun xhat => R (xhat, y)

end Audit.A3546s6
