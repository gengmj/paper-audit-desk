import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s7

noncomputable def graphSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup (spectrum ℝ (G.adjMatrix ℝ))

def claim_1 : Prop :=
  ∀ (r n : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    1 ≤ r → Fintype.card V = n → G.CliqueFree (r + 1) →
    graphSpectralRadius G ≤ (1 - 1 / (r : ℝ)) * (n : ℝ)

end Audit.A3649s7
