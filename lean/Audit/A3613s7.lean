import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s7

open Classical in
noncomputable def KddGraph (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (fun p q => (∃ a b, p = Sum.inl a ∧ q = Sum.inr b) ∨ (∃ a b, p = Sum.inr b ∧ q = Sum.inl a))
def IsRegularDeg {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v : V, Nat.card (G.neighborSet v) = d
def IsBipartiteGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v
open Classical in
noncomputable def homCount {V W : Type*} (G : SimpleGraph V) (Hrel : W → W → Prop) : ℕ :=
  Nat.card {f : V → W // ∀ u v : V, G.Adj u v → Hrel (f u) (f v)}
def claim_1 : Prop :=
  ∀ (N d : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (W : Type*) (Hrel : W → W → Prop),
    Fintype.card V = N → IsRegularDeg G d → IsBipartiteGraph G →
    (homCount G Hrel : ℝ) ≤
      (homCount (KddGraph d) Hrel : ℝ) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s7
