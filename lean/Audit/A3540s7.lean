import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s7

noncomputable def dotR {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  ∑ i, a i * b i

noncomputable def zstarF {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  ⨅ w ∈ S, dotR c w

noncomputable def suppF {d : ℕ} (S : Set (Fin d → ℝ)) (v : Fin d → ℝ) : ℝ :=
  ⨆ w ∈ S, dotR v w

noncomputable def spoPlusLoss {d : ℕ} (S : Set (Fin d → ℝ))
    (wstar : (Fin d → ℝ) → Fin d → ℝ) (hat c : Fin d → ℝ) : ℝ :=
  suppF S (c - 2 • hat) + 2 * dotR hat (wstar c) - zstarF S c

noncomputable def spoPlusRisk {d : ℕ} (S : Set (Fin d → ℝ))
    (wstar : (Fin d → ℝ) → Fin d → ℝ)
    (μ : MeasureTheory.Measure (Fin d → ℝ)) (hat : Fin d → ℝ) : ℝ :=
  ∫ c, spoPlusLoss S wstar hat c ∂μ

noncomputable def claim_1 : Prop :=
  ∀ (d : ℕ) (S : Set (Fin d → ℝ))
    (μ : MeasureTheory.Measure (Fin d → ℝ))
    (wstar : (Fin d → ℝ) → Fin d → ℝ) (cbar : Fin d → ℝ),
    S.Nonempty →
    IsCompact S →
    Convex ℝ S →
    (∀ c, wstar c ∈ S ∧ ∀ w ∈ S, dotR c (wstar c) ≤ dotR c w) →
    cbar = ∫ c, c ∂μ →
    MeasureTheory.Integrable (fun c => c) μ →
    (∀ x, μ {x} = 0) →
    μ.map (fun c => 2 • cbar - c) = μ →
    (∀ hat, spoPlusRisk S wstar μ cbar ≤ spoPlusRisk S wstar μ hat) ∧
    ((interior S).Nonempty →
      ∀ hat, spoPlusRisk S wstar μ hat ≤ spoPlusRisk S wstar μ cbar → hat = cbar)

end Audit.A3540s7
