import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s19

noncomputable def sp {X : Type} [Fintype X] (f g : X → ℝ) : ℝ :=
  (∑ x : X, f x * g x) / (Fintype.card X : ℝ)

noncomputable def l1Norm {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x : X, |f x|) / (Fintype.card X : ℝ)

noncomputable def linfNorm {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  ⨆ x : X, |f x|

noncomputable def assocMeasure {X : Type} [DecidableEq X] (p : ℝ) (U : Finset X) (x : X) : ℝ :=
  if x ∈ U then p⁻¹ else 0

def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X],
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P],
  ∀ (U : Ω → Finset X) (p : ℝ), 0 < p → p ≤ 1 →
  (∀ A : Finset X,
    P {ω : Ω | U ω = A} =
      ENNReal.ofReal (p ^ A.card * (1 - p) ^ (Fintype.card X - A.card))) →
  ∀ (ε R : ℝ) (H : X → ℝ) (Γ Δ : Set (X → ℝ)),
    (∀ x : X, 0 ≤ H x) → l1Norm H ≤ ε → linfNorm H ≤ R →
    (∀ φ : X → ℝ, φ ∈ Γ → ∃ ψ : X → ℝ, ψ ∈ convexHull ℝ Δ ∧ ∀ x : X, |φ x - ψ x| ≤ H x) →
    ∀ (μ : Ω → X → ℝ),
      (∀ ω : Ω, ∀ x : X, μ ω x = assocMeasure p (U ω) x) →
      P {ω : Ω |
        (⨆ φ : X → ℝ, ⨆ _ : φ ∈ Γ,
          |sp (fun x : X => μ ω x - 1) φ|) ≤
        (⨆ ψ : X → ℝ, ⨆ _ : ψ ∈ Δ,
          |sp (fun x : X => μ ω x - 1) ψ|) + 3 * ε} ≥
        ENNReal.ofReal (1 - 2 * Real.exp (-(ε ^ 2 * p * (Fintype.card X : ℝ) / (3 * R ^ 2))))

end Audit.A3450s19
