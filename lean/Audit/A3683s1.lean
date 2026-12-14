import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3683s1

def perMat {n : ℕ} (A : Fin n → Fin n → ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)

def claim_1 : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℂ),
    perMat (fun i j => v i * star (v j)) =
      ↑(n.factorial) * ∏ i, ↑(‖v i‖ ^ 2)

end Audit.A3683s1
