import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s13

open scoped Classical

noncomputable def indepSetsOf (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.powerset.filter (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)

noncomputable def numIndep (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  (indepSetsOf V G).card

def kdd (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (fun x y => Sum.isLeft x && Sum.isRight y)

def claim_1 : Prop :=
  ∀ (d N : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V = N → G.IsRegularOfDegree d →
    (numIndep V G : ℝ) ≤ (numIndep (Fin d ⊕ Fin d) (kdd d) : ℝ) ^ ((N : ℝ) / (2 * d)) ∧
    (numIndep (Fin d ⊕ Fin d) (kdd d) : ℝ) ^ ((N : ℝ) / (2 * d)) = ((2 : ℝ) ^ (d + 1) - 1) ^ ((N : ℝ) / (2 * d))

end Audit.A3613s13
