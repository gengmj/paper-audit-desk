import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3671s1

noncomputable def F (n : ℕ) (v : Fin n → ℤ) (ξ : ℝ) : ℝ :=
  ∏ j : Fin n, |Real.cos (Real.pi * ξ * (v j : ℝ))|

noncomputable def G (n : ℕ) (v : Fin n → ℤ) (ξ : ℝ) : ℝ :=
  ∏ j : Fin n, (15/16 + (1/16) * Real.cos (2 * Real.pi * ξ * (v j : ℝ)))

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℤ) (ξ : ℝ),
    0 ≤ ξ → ξ ≤ 1 → F n v ξ ≤ (G n v ξ) ^ 4

end Audit.A3671s1
