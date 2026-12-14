import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s9

def fundVol {d : ℕ} (w : Fin d → (Fin d → ℝ)) : ℝ :=
  |Matrix.det (Matrix.of w)|

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (Γ : AddSubgroup (Fin d → ℝ)),
    (∃ v : Fin d → (Fin d → ℝ), LinearIndependent ℝ v ∧
      ∀ x : Fin d → ℝ, x ∈ Γ ↔ x ∈ Submodule.span ℤ (Set.range v)) →
    ∃ w : Fin d → (Fin d → ℝ), LinearIndependent ℝ w ∧
      (∀ j, w j ∈ Γ) ∧
      (∀ x : Fin d → ℝ, x ∈ Γ ↔ x ∈ Submodule.span ℤ (Set.range w)) ∧
      (∏ i, ‖w i‖) ≤ (C * (d : ℝ)) ^ (C * (d : ℝ)) * fundVol w

end Audit.A3562s9
