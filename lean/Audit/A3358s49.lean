import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s49

def claim_1 : Prop :=
  ∀ (n m : ℕ) (y : Fin n → ℝ) (X : Fin n → Fin m → ℝ) (t : ℝ),
  (∑ i : Fin n, y i) = 0 →
  (∀ j : Fin m, (∑ i : Fin n, X i j) = 0) →
  (∀ j : Fin m, (∑ i : Fin n, (X i j)^2) = 1) →
  t ≥ 0 →
  ∃ beta : Fin m → ℝ,
    (∀ j : Fin m, beta j ≥ 0) ∧
    (∑ j : Fin m, |beta j|) ≤ t ∧
    (∀ gamma : Fin m → ℝ,
      (∀ j : Fin m, gamma j ≥ 0) →
      (∑ j : Fin m, |gamma j|) ≤ t →
      (∑ i : Fin n, (y i - ∑ j : Fin m, X i j * beta j)^2) ≤
      (∑ i : Fin n, (y i - ∑ j : Fin m, X i j * gamma j)^2))

end Audit.A3358s49
