import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s23

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def claim_1 : Prop :=
  ∀ (p : ι → ℝ) (F : ι → E → ℝ) (f : E → ℝ) (ε : ℝ) (σ : ℝ) (B_ε : ℝ),
    (∀ k, 0 ≤ p k) →
    (Finset.univ.sum p = 1) →
    (∀ w, f w = ∑ k, p k * F k w) →
    0 < ε →
    (∀ w, ∑ k, p k * ‖fderiv ℝ (F k) w - fderiv ℝ f w‖^2 ≤ σ^2) →
    (∃ w, ‖fderiv ℝ f w‖^2 > ε) →
    (∀ w, ‖fderiv ℝ f w‖^2 > ε →
      ∑ k, p k * ‖fderiv ℝ (F k) w‖^2 ≤ B_ε^2 * ‖fderiv ℝ f w‖^2) →
    0 < B_ε →
    (∀ w, ‖fderiv ℝ f w‖^2 > ε →
      ∑ k, p k * ‖fderiv ℝ (F k) w - fderiv ℝ f w‖^2 ≥ B_ε)

end Audit.A3728s23
