import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s26

def IndFinset {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, G.Adj u v → u = v
open Classical in
noncomputable def countInd {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {I : Finset V // IndFinset G I}
open Classical in
noncomputable def degNat {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (G.neighborSet v)
open Classical in
noncomputable def edgeSets {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Finset V) :=
  (Finset.univ.powersetCard 2).filter (fun s => ∃ u ∈ s, ∃ v ∈ s, G.Adj u v)
open Classical in
noncomputable def edgeProd {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  ∏ s ∈ edgeSets G, ((∑ u ∈ s, (2 : ℝ) ^ degNat G u) - 1) ^ ((1 : ℝ) / (∏ u ∈ s, (degNat G u : ℝ)))
def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ v : V, ∃ u : V, G.Adj v u) →
    (countInd G : ℝ) ≤ edgeProd G

end Audit.A3613s26
