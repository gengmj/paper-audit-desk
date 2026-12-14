import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s9

def claim_1 : Prop :=
  ∀ (x : ℕ → ℝ) (μ G : ℝ) (K R : ℕ),
    (∀ r : ℕ, 1 ≤ r → (∀ ηseq : ℕ → ℝ, ηseq r ≤ 1 / μ →
      x r ≥ x (r - 1) * (1 - 2 * μ * ηseq r) ^ K + ηseq r * G / 2 * ∑ τ ∈ Finset.range K, (1 - (1 - 2 * μ * ηseq r) ^ τ))) →
    ∃ c : ℝ, 0 < c ∧ ∀ (ηseq : ℕ → ℝ) (r : ℕ), 1 ≤ r → ηseq r ≤ 1 / μ →
      x r ≥ x (r - 1) * (1 - 2 * μ * ηseq r) ^ K + ηseq r * G / 2 * ∑ τ ∈ Finset.range K, (1 - (1 - 2 * μ * ηseq r) ^ τ) →
      x r ≥ c * min (x 0) (G / (μ * R))

end Audit.A3673s9
