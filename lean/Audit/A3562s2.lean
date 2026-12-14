import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s2

def claim_1 : Prop :=
  ∀ (V : Type) (Df : ℕ → Finset ℝ) (Gr : ℕ → ℝ → Finset V)
    (PAV : ℕ → V → ℝ) (n : ℕ) (α : ℝ),
    0 < α → α < 1 →
    ∑ d ∈ (Df n).filter (fun d => (2 : ℝ) ^ (d - (n : ℝ)) ≤ α ^ n),
      ∑ W ∈ Gr n d, PAV n W ≤ (n : ℝ) * α ^ n

end Audit.A3562s2
