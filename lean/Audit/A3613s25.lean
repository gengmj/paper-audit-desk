import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s25

open scoped Classical

noncomputable def indepSetsOf (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.powerset.filter (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)

noncomputable def numIndep (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  (indepSetsOf V G).card

noncomputable def edgeBound (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v =>
    ((2 : ℝ) ^ G.degree u + (2 : ℝ) ^ G.degree v - 1) ^
      (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
    fun u v => by ring⟩ e

def claim_1 : Prop :=
  (∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ v : V, G.degree v ≠ 0) → G.Colorable 2 → (numIndep V G : ℝ) ≤ edgeBound V G) →
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ v : V, G.degree v ≠ 0) → (numIndep V G : ℝ) ≤ edgeBound V G

end Audit.A3613s25
