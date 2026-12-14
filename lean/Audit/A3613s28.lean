import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s28

open Classical in
noncomputable def KddGraph (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (fun p q => (∃ a b, p = Sum.inl a ∧ q = Sum.inr b) ∨ (∃ a b, p = Sum.inr b ∧ q = Sum.inl a))
open Classical in
noncomputable def copiesGraph {V : Type*} (t : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin t × V) :=
  SimpleGraph.fromRel (fun p q => p.1 = q.1 ∧ G.Adj p.2 q.2)
def IndFinset {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, G.Adj u v → u = v
open Classical in
noncomputable def countIndSize {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {I : Finset V // IndFinset G I ∧ I.card = k}
def IsRegularDeg {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v : V, Nat.card (G.neighborSet v) = d
def IsBipartiteGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v
def claim_1 : Prop :=
  ∀ (N d : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V = N → IsRegularDeg G d → IsBipartiteGraph G →
    ∀ k : ℕ, countIndSize (copiesGraph d G) k ≤ countIndSize (copiesGraph (N / 2) (KddGraph d)) k

end Audit.A3613s28
