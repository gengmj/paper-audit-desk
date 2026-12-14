import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s15

def claim_1 : Prop :=
  ∀ (n r : ℕ) (D : Finset ℕ) (α : ℕ → ℝ),
    D ⊆ Finset.range n →
    (∑ x ∈ Finset.range n, α x = (r : ℝ)) →
    (∀ x, 0 ≤ α x) →
    (∀ x ∈ Finset.range n \ D, α x ≤ ((Real.log (n : ℝ)) ^ 2)⁻¹) →
    (∑ x ∈ Finset.range n \ D, (α x) ^ 2 ≤ (r : ℝ) * ((Real.log (n : ℝ)) ^ 2)⁻¹)

end Audit.A3624s15
