import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s4

abbrev Label1 : Type := {y : ℝ // y = 1 ∨ y = -1}

def CondRisk (φ : ℝ → ℝ) (η α : ℝ) : ℝ := η * φ α + (1 - η) * φ (-α)

noncomputable def HFun (φ : ℝ → ℝ) (η : ℝ) : ℝ := ⨅ α : ℝ, CondRisk φ η α

noncomputable def HMinusFun (φ : ℝ → ℝ) (η : ℝ) : ℝ :=
  ⨅ α : {α : ℝ // α * (2 * η - 1) ≤ 0}, CondRisk φ η α.1

noncomputable def TildePsi (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  HMinusFun φ ((1 + θ) / 2) - HFun φ ((1 + θ) / 2)

noncomputable def ConjFun (ψ : ℝ → ℝ) (u : ℝ) : ℝ := ⨆ v : ℝ, v * u - ψ v

noncomputable def PsiTransform (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ⨆ u : ℝ, u * θ - ConjFun (TildePsi φ) u

noncomputable def ClassificationCalibrated (φ : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, η ≠ 1 / 2 → HFun φ η < HMinusFun φ η

noncomputable def RNat {d : ℕ} (X : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ)
    (μ : MeasureTheory.Measure (↥X × Label1)) : ℝ :=
  (μ {p : ↥X × Label1 | f p.1.1 * p.2.1 ≤ 0}).toReal

noncomputable def RAdv {d : ℕ} (X : Set (Fin d → ℝ)) (ε : ℝ)
    (f : (Fin d → ℝ) → ℝ)
    (μ : MeasureTheory.Measure (↥X × Label1)) : ℝ :=
  (μ {p : ↥X × Label1 | ∃ x' : Fin d → ℝ, x' ∈ X ∧ ‖x' - p.1.1‖ ≤ ε ∧ f x' * p.2.1 ≤ 0}).toReal

noncomputable def RNatStar {d : ℕ} (X : Set (Fin d → ℝ))
    (μ : MeasureTheory.Measure (↥X × Label1)) : ℝ :=
  ⨅ f : (Fin d → ℝ) → ℝ, RNat X f μ

noncomputable def RPhi {d : ℕ} (X : Set (Fin d → ℝ)) (φ : ℝ → ℝ)
    (f : (Fin d → ℝ) → ℝ)
    (μ : MeasureTheory.Measure (↥X × Label1)) : ℝ :=
  ∫ p : ↥X × Label1, φ (f p.1.1 * p.2.1) ∂μ

noncomputable def RPhiStar {d : ℕ} (X : Set (Fin d → ℝ)) (φ : ℝ → ℝ)
    (μ : MeasureTheory.Measure (↥X × Label1)) : ℝ :=
  ⨅ f : (Fin d → ℝ) → ℝ, RPhi X φ f μ

noncomputable def BoundaryExpect {d : ℕ} (X : Set (Fin d → ℝ)) (ε : ℝ) (φ : ℝ → ℝ)
    (f : (Fin d → ℝ) → ℝ) (lam : ℝ)
    (μ : MeasureTheory.Measure (↥X × Label1)) : ℝ :=
  ∫ p : ↥X × Label1,
    ⨆ x' : {x' : Fin d → ℝ // x' ∈ X ∧ ‖x' - p.1.1‖ ≤ ε},
      φ (f x'.1 * f p.1.1 / lam) ∂μ

noncomputable def claim_1 : Prop :=
  ∀ (d : ℕ) (X : Set (Fin d → ℝ)) (ε : ℝ) (φ : ℝ → ℝ) (ξ θ : ℝ),
    2 ≤ Set.encard X →
    0 ≤ ε →
    ClassificationCalibrated φ →
    (∀ x : ℝ, 0 ≤ φ x) →
    Filter.Tendsto φ Filter.atTop (nhds 0) →
    0 < ξ →
    0 ≤ θ →
    θ ≤ 1 →
    ∃ (μ : MeasureTheory.Measure (↥X × Label1)),
      ∃ (_ : MeasureTheory.IsProbabilityMeasure μ),
        ∃ f : (Fin d → ℝ) → ℝ,
          ∃ lam : ℝ,
            0 < lam ∧
            RAdv X ε f μ - RNatStar X μ = θ ∧
            PsiTransform φ (θ - BoundaryExpect X ε φ f lam μ) ≤
              RPhi X φ f μ - RPhiStar X φ μ ∧
            RPhi X φ f μ - RPhiStar X φ μ ≤
              PsiTransform φ (θ - BoundaryExpect X ε φ f lam μ) + ξ

end Audit.A3471s4
