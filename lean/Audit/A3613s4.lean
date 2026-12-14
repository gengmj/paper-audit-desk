import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s4

noncomputable def indSets {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun I => ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y

noncomputable def indepPoly {V : Type*} [Fintype V] [DecidableEq V] (lam : ℝ) (G : SimpleGraph V) : ℝ :=
  ∑ I ∈ indSets G, lam ^ I.card

def doubleCover {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Bool) :=
  SimpleGraph.fromRel fun p q => p.2 ≠ q.2 ∧ G.Adj p.1 q.1

def indepFrom {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

def bipInduced {V : Type*} (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∃ c : V → Fin 2, ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → c x ≠ c y

noncomputable def indepPairs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Finset V × Finset V) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter fun p => indepFrom G p.1 p.2

noncomputable def Jset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Finset V × Finset V) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter fun p => indepFrom G p.1 p.2 ∧ bipInduced G (p.1 ∪ p.2)

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ), 0 ≤ lam →
    indepPoly lam (doubleCover G) =
        ∑ I ∈ indSets (doubleCover G), lam ^ I.card ∧
      (∑ I ∈ indSets (doubleCover G), lam ^ I.card) =
        ∑ p ∈ indepPairs G, lam ^ (p.1.card + p.2.card) ∧
      (∑ p ∈ indepPairs G, lam ^ (p.1.card + p.2.card)) ≥
        ∑ p ∈ Jset G, lam ^ (p.1.card + p.2.card) ∧
      (∑ p ∈ Jset G, lam ^ (p.1.card + p.2.card)) =
        ∑ A ∈ indSets G, ∑ B ∈ indSets G, lam ^ (A.card + B.card) ∧
      (∑ A ∈ indSets G, ∑ B ∈ indSets G, lam ^ (A.card + B.card)) =
        indepPoly lam G ^ 2

end Audit.A3613s4
