import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s12

def SubGLe {α : Type*} (E : (α → ℝ) → ℝ) (Y Z : α → ℝ) (μ τ : ℝ) : Prop :=
  (E (fun w => Real.log (Y w / Z w)) ≤ μ) ∧
  (∀ w, Y w ≠ 0 → Z w ≠ 0) ∧
  (∀ lam : ℝ, E (fun w => Real.exp (lam * (Real.log (Y w / Z w) - E (fun v => Real.log (Y v / Z v))))) ≤ Real.exp (lam ^ 2 * τ ^ 2 / 2))
def AdaptiveGame {α : Type*} (E : (α → ℝ) → ℝ) (k : ℕ) (μ τ : ℕ → ℝ)
    (U V : (ℕ → α) → ℕ → α → ℝ) : Prop :=
  ∀ hist : ℕ → α, ∀ i, i < k → SubGLe E (U hist i) (V hist i) (μ i) (τ i)
def claim_1 : Prop :=
  ∀ (α β : Type*) (Eα : (α → ℝ) → ℝ) (Eβ : (β → ℝ) → ℝ) (k i : ℕ) (μ τ : ℕ → ℝ),
    (∀ j, j < k → 0 ≤ μ j ∧ 0 ≤ τ j) →
    ∀ (U V : (ℕ → α) → ℕ → α → ℝ) (JU JV : β → ℝ),
      AdaptiveGame Eα k μ τ U V →
      SubGLe Eβ JU JV (∑ j ∈ Finset.Icc i k, μ j) (Real.sqrt (∑ j ∈ Finset.Icc 1 k, τ j ^ 2))

end Audit.A3633s12
