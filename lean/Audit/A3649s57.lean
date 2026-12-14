import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s57

def claim_1 : Prop :=
  ∀ (n r : ℕ) (K : ℕ → ℕ → ℕ → ℕ) (x muT muG : ℝ),
    (x ^ r = ∑ s ∈ Finset.Icc 2 r, ((s : ℝ) - 1) * (K r n s : ℝ) * x ^ (r - s)) →
    (∀ y : ℝ, y ^ r = ∑ s ∈ Finset.Icc 2 r, ((s : ℝ) - 1) * (K r n s : ℝ) * y ^ (r - s) → y ≤ x) →
    muG < x →
    muG < muT ∧ x = muT ∧ muT ^ r = ∑ s ∈ Finset.Icc 2 r, ((s : ℝ) - 1) * (K r n s : ℝ) * muT ^ (r - s)

end Audit.A3649s57
