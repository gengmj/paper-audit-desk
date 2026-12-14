import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s5

open MeasureTheory
noncomputable def invGammaLaw (a : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (if 0 < x then (Real.Gamma a)⁻¹ * Real.rpow x (-a - 1) * Real.exp (-(x⁻¹)) else 0))
def IsInvGamma {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (a : ℝ) : Prop :=
  μ.map X = invGammaLaw a
def Indep2 {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) (X : Ω → A) (Y : Ω → B) : Prop :=
  μ.map (fun ω => ((X ω), (Y ω))) = (μ.map X).prod (μ.map Y)
def Indep3 {Ω A B C : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) : Prop :=
  μ.map (fun ω => (((X ω), (Y ω)), (Z ω))) = ((μ.map X).prod (μ.map Y)).prod (μ.map Z)
def claim_1 : Prop :=
  ∀ (ℓ N : ℕ), 1 ≤ ℓ → ℓ < N →
    ∀ (α β : ℕ → ℝ),
      (∀ k : ℕ, ℓ < k → k ≤ N → 0 < α k) →
      (∀ k : ℕ, ℓ ≤ k → k ≤ N → 0 < β k) →
      (∀ k : ℕ, ℓ < k → k ≤ N → β k = β ℓ + α k) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
        ∀ (η b η' b' ζ : Ω → ℕ → ℝ),
          (∀ ω : Ω, ∀ k : ℕ, ℓ < k → k ≤ N → 0 < η ω k) →
          (∀ ω : Ω, ∀ k : ℕ, ℓ ≤ k → k ≤ N → 0 < b ω k) →
          (∀ ω : Ω, ζ ω ℓ = b ω ℓ) →
          (∀ ω : Ω, ∀ k : ℕ, ℓ < k → k ≤ N →
            η' ω k = b ω k * (1 + η ω k / ζ ω (k - 1)) ∧
            ζ ω k = b ω k * (1 + ζ ω (k - 1) / η ω k) ∧
            b' ω k = (ζ ω (k - 1))⁻¹ + (η ω k)⁻¹) →
          Indep2 μ η b →
          (∀ k : ℕ, ℓ < k → k ≤ N → IsInvGamma μ (fun ω => η ω k) (α k)) →
          (∀ k : ℕ, ℓ ≤ k → k ≤ N → IsInvGamma μ (fun ω => b ω k) (β k)) →
          Indep3 μ η' b' (fun ω => ζ ω N) ∧
          (∀ k : ℕ, ℓ < k → k ≤ N → IsInvGamma μ (fun ω => η' ω k) (α k)) ∧
          (∀ k : ℕ, ℓ < k → k ≤ N → IsInvGamma μ (fun ω => b' ω k) (β k)) ∧
          IsInvGamma μ (fun ω => ζ ω N) (β ℓ)

end Audit.A3546s5
