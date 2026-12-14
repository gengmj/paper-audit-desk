import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s48

def claim_1 : Prop :=
  ∀ k d s : ℕ, 0 < k → d ≤ k →
    Filter.Tendsto
      (fun n : ℕ => (Nat.choose (n - s - d) (k - d) : ℝ) /
        (Nat.choose (n - d) (k - d) : ℝ))
      Filter.atTop (nhds ((1 - 1 / (k : ℝ)) ^ (k - d)))

end Audit.A3526s48
