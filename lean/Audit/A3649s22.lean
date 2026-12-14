import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s22

def has_two_high_degree {n : ℕ} (deg : Fin n → ℕ) (d : ℕ) : Prop :=
  ∃ (S : Finset (Fin n)), S.card = 2 ∧
    (∀ v ∈ S, deg v = d) ∧
    (∀ v ∉ S, deg v = d - 1)

def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : n ≥ 4) (deg : Fin n → ℕ) (m : ℕ) (μ : ℝ),
  has_two_high_degree deg (n - 1) →
  (∑ v : Fin n, (deg v : ℕ)) = 2 * m →
  μ - 2 * (m : ℝ) / (n : ℝ) > 1 / (2 * (m : ℝ) + 2 * (n : ℝ))

end Audit.A3649s22
