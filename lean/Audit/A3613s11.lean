import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s11

open Classical in
noncomputable def KddGraph (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (fun p q => (∃ a b, p = Sum.inl a ∧ q = Sum.inr b) ∨ (∃ a b, p = Sum.inr b ∧ q = Sum.inl a))
open Classical in
noncomputable def bipartiteDoubleCover {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Fin 2) :=
  SimpleGraph.fromRel (fun p q => p.2 ≠ q.2 ∧ G.Adj p.1 q.1)
def IndFinset {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, G.Adj u v → u = v
open Classical in
noncomputable def independencePoly {V : Type*} [Fintype V] [DecidableEq V] (lam : ℝ) (G : SimpleGraph V) : ℝ :=
  ∑ I : Finset V, if IndFinset G I then lam ^ I.card else 0
def IsRegularDeg {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v : V, Nat.card (G.neighborSet v) = d
def claim_1 : Prop :=
  ∀ (N d : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ),
    Fintype.card V = N → IsRegularDeg G d → 0 ≤ lam →
    independencePoly lam (bipartiteDoubleCover G) ≤
      (independencePoly lam (KddGraph d)) ^ ((N : ℝ) / (d : ℝ))

end Audit.A3613s11
