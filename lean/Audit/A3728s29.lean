import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s29

def claim_1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type} [Fintype ι]
    (p : ι → ℝ) (hw : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (w_k w_k_t e gradF : ι → E) (w gradf : E)
    (L γ μ_bar B : ℝ) (M : ℝ),
    L > 0 → γ ≥ 0 → μ_bar > 0 → B ≥ 0 →
    (∀ k, ‖e k‖ ≤ γ * ‖gradF k‖) →
    (∀ k, ‖w_k k - w‖ ≤ (1 + γ) / μ_bar * ‖gradF k‖) →
    (∑ k, p k * ‖gradF k‖ ^ 2) ≤ B ^ 2 * ‖gradf‖ ^ 2 →
    M ≤ ∑ k, p k * (L * ‖w_k k - w_k_t k‖ + ‖e k‖) ∧
    ∑ k, p k * (L * ‖w_k k - w_k_t k‖ + ‖e k‖) ≤
      (L * (1 + γ) / μ_bar + γ) * ∑ k, p k * ‖gradF k‖ ∧
    (L * (1 + γ) / μ_bar + γ) * ∑ k, p k * ‖gradF k‖ ≤
      (L * (1 + γ) / μ_bar + γ) * B * ‖gradf‖

end Audit.A3728s29
