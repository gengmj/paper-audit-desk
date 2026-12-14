import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s3

def claim_1 : Prop :=
  ∀ (α : Type) (G T : α) (r : ℕ) (μG : ℝ) (kG kT : ℕ → ℝ),
    G ≠ T →
    (∀ s : ℕ, 2 ≤ s → s ≤ r → kG s < kT s) →
    μG ^ r < ∑ s ∈ Finset.Icc 2 r, ((s : ℝ) - 1) * kT s * μG ^ (r - s)

end Audit.A3649s3
