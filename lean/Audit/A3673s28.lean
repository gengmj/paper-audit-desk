import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s28

def claim_1 : Prop :=
  ∀ (variance smooth hessSim quadratic : Prop) (_ : variance) (_ : smooth) (_ : hessSim) (_ : quadratic)
    (β δ μ σ D F : ℝ) (K N : ℕ) (etaG : ℝ) (EgradBar : ℕ → ℝ),
    etaG = 1 →
    ((∃ (C : ℝ) (p : ℕ → ℕ → ℝ) (etaL : ℝ),
      0 ≤ C ∧ etaL ≤ min (1 / (10 * β)) (min (1 / (22 * δ * K)) (1 / (10 * μ * K))) ∧
      μ > 0 ∧ ∀ R : ℕ, (R : ℝ) ≥ max (20 * β / μ) (max ((44 * δ * K + 20 * μ * K) / μ) (20 * K)) →
        EgradBar R ≤ C * (β * σ ^ 2 / (μ * R * K * N) + μ * D ^ 2 * Real.exp (-(μ / (20 * β + 44 * δ * K + 20 * μ * K)) * R * K))) ∧
    (∃ (C : ℝ) (p : ℕ → ℕ → ℝ) (etaL : ℝ),
      0 ≤ C ∧ etaL ≤ min (1 / (10 * β)) (1 / (22 * δ * K)) ∧
      ∀ R : ℕ, 1 ≤ R →
        EgradBar R ≤ C * (σ * Real.sqrt (β * F) / Real.sqrt (R * K * N) + (β + δ * K) * F / (R * K))))

end Audit.A3673s28
