import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s26

def claim_1 : Prop :=
  ∀ lam tau1 tau2 tau : ℝ, ∀ m : ℕ → ℝ,
    0 ≤ tau1 → 0 ≤ tau2 → tau1 ≤ tau → tau2 ≤ tau → tau ≤ 1 / 4 →
    (∑' k : ℕ, if 3 ≤ k then lam ^ k / (Nat.factorial k : ℝ) * m k else 0) ≤
      33 * tau1 ^ ((5 : ℝ) / 2) * lam ^ 2 + 32 * tau2 ^ ((5 : ℝ) / 2) * lam ^ 2 ∧
    33 * tau1 ^ ((5 : ℝ) / 2) * lam ^ 2 + 32 * tau2 ^ ((5 : ℝ) / 2) * lam ^ 2 ≤
      55 * tau ^ ((5 : ℝ) / 2) * lam ^ 2

end Audit.A3633s26
