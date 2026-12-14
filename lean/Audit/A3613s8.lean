import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s8

def HomType {V W : Type*} (adjG : V → V → Prop) (adjH : W → W → Prop) : Type _ :=
  {f : V → W // ∀ u v, adjG u v → adjH (f u) (f v)}
def LoopAdj : Bool → Bool → Prop :=
  fun a b => a = false ∨ b = false
def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ∃ e : HomType G.Adj LoopAdj ≃ {I : Set V // ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v},
      ∀ f, (e f).1 = {v | f.1 v = true}

end Audit.A3613s8
