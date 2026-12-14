import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s36

structure Graph where
  vertex : Type
  adj : vertex → vertex → Prop
  degree : vertex → Nat
  degreeCount : Nat → Nat
  edgeCount : Nat
  cliqueNumber : Nat
  spectralRadius : ℝ

def degreeG (G : Graph) (v : G.vertex) : Nat := G.degree v

def claim_1 : Prop :=
  ∀ (G : Graph) (n m k δ : Nat),
    6 ≤ n →
    3 ≤ k →
    3 ≤ n - k →
    2 * m = δ * n + k →
    δ * n + k ≤ (n - 2) * n + (n - 3) →
    m + n > 0 →
    (3 : ℝ) - 9 / n ≤
        ((n - k : ℝ) * k) / n ∧
      ((n - k : ℝ) * k) / n ≤
        2 - (2 : ℝ) * n / (m + n) + n / (4 * (m + n) ^ 2) ∧
      2 - (2 : ℝ) * n / (m + n) + n / (4 * (m + n) ^ 2) ≤
        2 - (4 : ℝ) * n / (n ^ 2 + n - 3) +
          n / (n ^ 2 + n - 3) ^ 2

end Audit.A3649s36
