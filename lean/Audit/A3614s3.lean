import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3614s3

def claim_1 : Prop :=
  ∀ n : ℕ,
    (∃ x₁ x₂ x₃ x₄ : ℤ,
      x₁ % 20 = 12 ∧ x₂ % 20 = 12 ∧ x₃ % 20 = 12 ∧ x₄ % 20 = 12 ∧
      x₁ ^ 2 + 2 * x₂ ^ 2 + 4 * x₃ ^ 2 + 8 * x₄ ^ 2 = (n : ℤ)) →
    (∃ y₁ y₂ y₃ y₄ : ℤ,
      y₁ % 20 = 12 ∧ y₂ % 20 = 12 ∧ y₃ % 20 = 12 ∧ y₄ % 20 = 12 ∧
      y₁ ^ 2 + 2 * y₂ ^ 2 + 4 * y₃ ^ 2 + 8 * y₄ ^ 2 = (256 * n : ℤ))

end Audit.A3614s3
