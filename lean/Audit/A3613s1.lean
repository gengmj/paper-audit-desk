import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s1

def IsIndep {V : Type*} (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, G.Adj a b → False
def IndepFrom {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → False
def JPred {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) : Prop :=
  IndepFrom G A B ∧ (G.induce ((A ∪ B : Finset V) : Set V)).Colorable 2
def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ∃ e : ({A : Finset V // IsIndep G A} × {A : Finset V // IsIndep G A}) ≃
        {p : Finset V × Finset V // JPred G p.1 p.2},
      ∀ x, (e x).1.1.card + (e x).1.2.card = x.1.1.card + x.2.1.card

end Audit.A3613s1
