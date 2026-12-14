import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s17

def iCard (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun S : Finset V => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)).card
def claim_1 : Prop :=
  ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (N d : ℕ), Fintype.card V = N → (∀ v, G.degree v = d) →
      (iCard V G : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 + o d) * (N : ℝ))

end Audit.A3613s17
