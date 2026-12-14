import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s4

def claim_1 : Prop := ∀ n r : ℕ, ((n : ℝ) / r) ^ r ≤ (Nat.choose n r : ℝ) ∧ (Nat.choose n r : ℝ) ≤ (n : ℝ) ^ r / r.factorial ∧ (n : ℝ) ^ r / r.factorial ≤ (Real.exp 1 * (n : ℝ) / r) ^ r

end Audit.A3624s4
