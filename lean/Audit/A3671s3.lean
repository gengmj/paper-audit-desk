import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3671s3

def claim_1 : Prop :=
  ∀ (n : ℕ),
    (∑ M : (Fin n → Fin n → Bool),
      ((Matrix.det (fun i j : Fin n =>
        if M i j then (1 : ℤ) else (-1 : ℤ)) : ℤ) : ℝ) ^ 2)
      / (2 : ℝ) ^ (n * n) = (n.factorial : ℝ)

end Audit.A3671s3
