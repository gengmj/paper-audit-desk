import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s18

def claim_1 : Prop :=
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ]
      (a : Ω → Fin n → Fin n → ℝ),
    (∀ ω i j, a ω i j = a ω j i) →
    (∀ ω i, a ω i i = 0) →
    (∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) →
      ProbabilityTheory.IndepFun (fun ω => a ω i j) (fun ω => a ω k l) μ) →
    (∀ i j, i < j →
      MeasureTheory.integral μ (fun ω => a ω i j) = 1 / 2) →
    (∀ i j, i < j →
      MeasureTheory.integral μ
        (fun ω => (a ω i j ^ 2 -
          MeasureTheory.integral μ (fun ω' => a ω' i j ^ 2)) ^ 2) = 1 / 4) →
    (∀ i j k, i < j → 1 ≤ k →
      MeasureTheory.integral μ (fun ω => (a ω i j) ^ (2 * k)) = (1 / 4) ^ k) →
    True

end Audit.A3672s18
