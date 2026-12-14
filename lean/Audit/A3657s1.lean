import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3657s1

def claim_1 : Prop :=
  ∀ (n : ℕ) (u w : Fin n → ℝ),
  (∑ i, u i = ∑ i, w i) →
  ∀ z₁ z₂ : ℝ, ((∑ i, (u i - z₁)^2) - (∑ i, (w i - z₁)^2)) = ((∑ i, (u i - z₂)^2) - (∑ i, (w i - z₂)^2))

end Audit.A3657s1
