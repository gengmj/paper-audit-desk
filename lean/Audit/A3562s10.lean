import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s10

def claim_1 : Prop :=
  ∀ (V : Type) (Df : ℕ → Finset ℝ) (Gr : ℕ → ℝ → Finset V)
    (PAV : ℕ → V → ℝ),
    (∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop (nhds 0) ∧
      ∀ n : ℕ,
        ∑ d ∈ (Df n).filter (fun d => (100 : ℝ) / Real.sqrt n ≤ (2 : ℝ) ^ (d - (n : ℝ))),
          ∑ W ∈ Gr n d, PAV n W ≤
          (1 + u n) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ)))

end Audit.A3562s10
