import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s18

def has_two_low_degree {n : ℕ} (deg : Fin n → ℕ) (d : ℕ) : Prop :=
  ∃ (S : Finset (Fin n)), S.card = 2 ∧
    (∀ v ∈ S, deg v = d) ∧
    (∀ v ∉ S, deg v = d + 1)

def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : n ≥ 4) (deg : Fin n → ℕ) (m : ℕ) (μ : ℝ),
  has_two_low_degree deg (n - 2) →
  (∑ v : Fin n, (deg v : ℕ)) = 2 * m →
  (2 * m = n ^ 2 - n - 2) →
  μ = ((n : ℝ) - 3 + Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 7)) / 2

end Audit.A3649s18
