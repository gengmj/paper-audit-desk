import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s7

open MeasureTheory
noncomputable def yMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  volume.withDensity (fun y => ∏ i, ENNReal.ofReal (y i)⁻¹)
def claim_1 : Prop :=
  ∀ (N : ℕ) (θhat θ : ℕ → ℝ),
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      0 < θhat i + θ j ∧ θ j - θhat i < 0 ∧ 0 < θhat i) →
    ∀ (Ψ : (ℕ → ℝ) → (Fin N → ℝ) → ℂ)
      (μdens : ℕ → (Fin N → ℝ) → (Fin N → ℝ) → ℂ),
      ∀ (y0 : Fin N → ℝ) (n : ℕ), 1 ≤ n →
        MemLp (fun y => μdens n y0 y / Ψ θ y * ∏ i, (y i : ℂ)) 2 (yMeasure N)

end Audit.A3546s7
