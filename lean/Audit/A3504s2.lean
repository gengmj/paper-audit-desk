import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s2

open MeasureTheory ProbabilityTheory

noncomputable def condProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y P : Ω → ℤ) (a y : ℤ) : ℝ :=
  (μ {ω | P ω = 1 ∧ A ω = a ∧ Y ω = y}).toReal /
    (μ {ω | A ω = a ∧ Y ω = y}).toReal

noncomputable def gammaFun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y P : Ω → ℤ) (a : ℤ) : ℝ × ℝ :=
  (condProb μ A Y P a 0, condProb μ A Y P a 1)

noncomputable def polytop {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y Yhat : Ω → ℤ) (a : ℤ) : Set (ℝ × ℝ) :=
  convexHull ℝ
    {(0, 0), gammaFun μ A Y Yhat a,
      gammaFun μ A Y (fun ω => 1 - Yhat ω) a, (1, 1)}

def Derived {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X A R Yt : Ω → ℤ) : Prop :=
  ∃ κ : Kernel (ℤ × ℤ) ℤ, IsMarkovKernel κ ∧
    ∀ (s : Set ℤ) (t : Set (ℤ × ℤ)) (u : Set ℤ),
      MeasurableSet s → MeasurableSet t → MeasurableSet u →
      μ {ω | (R ω, A ω) ∈ t ∧ X ω ∈ u ∧ Yt ω ∈ s} =
        ∫⁻ ω in {ω | (R ω, A ω) ∈ t ∧ X ω ∈ u}, κ (R ω, A ω) s ∂μ

noncomputable def claim_1 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X A Y Yhat Ytilde : Ω → ℤ),
    Measurable X → Measurable A → Measurable Y →
    Measurable Yhat → Measurable Ytilde →
    (∀ ω, A ω = 0 ∨ A ω = 1) →
    (∀ ω, Y ω = 0 ∨ Y ω = 1) →
    (∀ ω, Yhat ω = 0 ∨ Yhat ω = 1) →
    (∀ ω, Ytilde ω = 0 ∨ Ytilde ω = 1) →
    (Derived μ X A Yhat Ytilde ↔
      ∀ a ∈ ({0, 1} : Set ℤ),
        gammaFun μ A Y Ytilde a ∈ polytop μ A Y Yhat a)

end Audit.A3504s2
