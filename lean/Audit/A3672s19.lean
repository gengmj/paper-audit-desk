import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s19

open MeasureTheory

noncomputable def expct {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂μ

noncomputable def varr {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - expct μ X) ^ 2 ∂μ

def claim_1 : Prop :=
  ∀ (n i j : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (a : ℕ → ℕ → Ω → ℝ),
    (1 ≤ i ∧ i < j ∧ j ≤ n) →
    MeasureTheory.Integrable (a i j) μ →
    MeasureTheory.Integrable (fun ω => (a i j ω) ^ 2) μ →
    ∃ σv : ℝ, expct μ (a i j) = 1 / 2 ∧
      varr μ (fun ω => (a i j ω) ^ 2) = 1 / 4 ∧
      (1 / 4 : ℝ) = σv ^ 2

end Audit.A3672s19
