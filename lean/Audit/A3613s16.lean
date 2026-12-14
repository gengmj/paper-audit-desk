import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s16

open Classical in
noncomputable def KddGraph (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (fun p q => (∃ a b, p = Sum.inl a ∧ q = Sum.inr b) ∨ (∃ a b, p = Sum.inr b ∧ q = Sum.inl a))
open Classical in
noncomputable def copiesGraph {V : Type*} (t : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin t × V) :=
  SimpleGraph.fromRel (fun p q => p.1 = q.1 ∧ G.Adj p.2 q.2)
def IndFinset {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, G.Adj u v → u = v
open Classical in
noncomputable def independencePoly {V : Type*} [Fintype V] [DecidableEq V] (lam : ℝ) (G : SimpleGraph V) : ℝ :=
  ∑ I : Finset V, if IndFinset G I then lam ^ I.card else 0
def IsRegularDeg {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v : V, Nat.card (G.neighborSet v) = d
def IsBipartiteGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v
def claim_1 : Prop :=
  ∀ (N d : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ),
    Fintype.card V = N → IsRegularDeg G d → IsBipartiteGraph G → 0 ≤ lam →
    independencePoly lam (copiesGraph d G) ≤
      independencePoly lam (copiesGraph (N / 2) (KddGraph d))

end Audit.A3613s16
