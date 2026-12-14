import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s51

structure SpectralGraph where
  V : Type
  graph : SimpleGraph V
  mu : ℝ
  maxDegree : Nat
  hasBook : Nat → Bool
  hasCompleteBipartite : Nat → Nat → Bool

def claim_1 : Prop :=
  ∀ (G : SpectralGraph) (k l n Delta : Nat),
    k ≤ l ∧
    l ≤ G.maxDegree ∧
    G.hasBook (k + 1) = false ∧
    G.hasCompleteBipartite 2 (l + 1) = false ∧
    G.graph.Connected →
      G.mu ≤
        ((k : ℝ) - (l : ℝ) +
            Real.sqrt (((k : ℝ) - (l : ℝ)) ^ 2 +
              4 * (Delta : ℝ) + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2

end Audit.A3649s51
