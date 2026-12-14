import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s10

def IsIndep {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v
noncomputable def IndepPoly {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ := by
  classical
  exact ∑ I ∈ Finset.univ.filter (fun I => IsIndep G I), lam ^ I.card
noncomputable def Deg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact G.degree v
def claim_1 : Prop :=
  ∀ (N d : ℕ) (V : Type*) [Fintype V] (G : SimpleGraph V) (lam : ℝ),
    Fintype.card V = N → (∀ v, Deg G v = d) → G.IsBipartite → 0 ≤ lam →
    IndepPoly G lam ≤ ((2 * (1 + lam) ^ d - 1 : ℝ) ^ ((N : ℝ) / (2 * (d : ℝ))))

end Audit.A3613s10
