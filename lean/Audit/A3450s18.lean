import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s18

noncomputable def inn {X : Type} [Fintype X] (f g : X → ℝ) : ℝ :=
  (∑ x, f x * g x) / (Fintype.card X : ℝ)
noncomputable def claim_1 : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (p ε R : ℝ) (H : X → ℝ),
    (∀ x, 0 ≤ H x) →
    ((∑ x, |H x|) / (Fintype.card X : ℝ) ≤ ε) →
    (∀ x, |H x| ≤ R) →
    ∀ (prob : MeasureTheory.Measure (Finset X)) [MeasurableSpace (Finset X)],
      (∀ U : Finset X, prob {U} = ENNReal.ofReal (p ^ (Finset.card U) * (1 - p) ^ (Fintype.card X - Finset.card U))) →
      ENNReal.ofReal (1 - 2 * Real.exp (-(ε ^ 2 * p * (Fintype.card X : ℝ) / (3 * R ^ 2)))) ≤
        prob {U : Finset X | ∀ φ ψ : X → ℝ, (∀ x, |φ x - ψ x| ≤ H x) →
          |inn ((fun x => if x ∈ U then p⁻¹ else 0) - fun _ => 1) φ -
            inn ((fun x => if x ∈ U then p⁻¹ else 0) - fun _ => 1) ψ| ≤ 3 * ε}

end Audit.A3450s18
