import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s4

def claim_1 : Prop :=
  ∀ r n : ℕ, ∀ ks : ℕ → ℝ, ∀ μG μT x : ℝ, ∀ Gne : Prop,
    Gne →
    x ^ r = ∑ s ∈ Finset.Icc 2 r, ((s : ℝ) - 1) * ks s * x ^ (r - s) →
    (∀ y : ℝ, y ^ r = ∑ s ∈ Finset.Icc 2 r, ((s : ℝ) - 1) * ks s * y ^ (r - s) →
      y ≤ x) →
    μG < x ∧ x = μT

end Audit.A3649s4
