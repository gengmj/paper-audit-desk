import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3572s1

def claim_1 : Prop :=
  ∃ n : ℕ, ∃ X1 X2 : Multiset (Fin n → ℝ), X1 ≠ X2 ∧
    ∀ m : ℕ, ∀ W : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      (X1.map (fun x i => max (W x i) 0)).sum =
        (X2.map (fun x i => max (W x i) 0)).sum

end Audit.A3572s1
