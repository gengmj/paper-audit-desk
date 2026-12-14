import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s1

def compSum (k n : ℕ) : ℚ := ∑ i ∈ (Fintype.piFinset (fun _ : Fin k => Finset.range (n + 1))).filter (fun i => (∑ j, i j) = n ∧ ∀ j, 1 ≤ i j), ∏ j, (1 / (Nat.factorial (3 * i j) : ℚ))
def claim_1 : Prop := ∀ (W : ℕ → ℚ) (n : ℕ), 1 ≤ n → W (3 * n) = (Nat.factorial (3 * n) : ℚ) * ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ k * compSum k n

end Audit.A3306s1
