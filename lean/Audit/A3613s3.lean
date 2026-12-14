import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s3

noncomputable def doubleCoverGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Fin 2) :=
  SimpleGraph.fromRel (fun a b => a.2 ≠ b.2 ∧ G.Adj a.1 b.1)
def IndepFinsets {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Type _ :=
  {I : Finset V // ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b}
def CrossIndepPairs {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Type _ :=
  {p : Finset V × Finset V // ∀ a ∈ p.1, ∀ b ∈ p.2, ¬ G.Adj a b}
def claim_1 : Prop :=
  ∀ (V : Type*) [DecidableEq V] (G : SimpleGraph V) (d : ℕ),
    (∀ a b : V × Fin 2, (doubleCoverGraph G).Adj a b ↔ (a.2 ≠ b.2 ∧ G.Adj a.1 b.1)) ∧
    ((∀ v : V, (G.neighborSet v).ncard = d) → ∀ x : V × Fin 2, ((doubleCoverGraph G).neighborSet x).ncard = d) ∧
    Nonempty (IndepFinsets (doubleCoverGraph G) ≃ CrossIndepPairs G)

end Audit.A3613s3
