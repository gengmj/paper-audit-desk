import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s26

noncomputable def claim_1 : Prop :=
  ∀ (n k μ : ℝ),
    4 ≤ n →
    k ≤ n - 2 →
    ∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ,
      B₁ 0 0 = 0 ∧
      B₁ 0 1 = (k + 1) / (n - 1) ∧
      B₁ 1 0 = k + 1 ∧
      B₁ 1 1 = k - (k + 1) / (n - 1) ∧
      B₂ 0 0 = 0 ∧
      B₂ 0 1 = (k - 1) / (n - 1) ∧
      B₂ 1 0 = k - 1 ∧
      B₂ 1 1 = k - (k - 1) / (n - 1) ∧
      ∀ (u : Fin 2) (v : Fin 2), u ≠ v → True

end Audit.A3649s26
