import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s14

def IndSets {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter (fun I => ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v)

def IndPoly {V : Type} [Fintype V] [DecidableEq V] (lam : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ I ∈ IndSets G, lam ^ I.card

def DisjointUnion {V : Type} (G : SimpleGraph V) (t : ℕ) : SimpleGraph (Fin t × V) where
  Adj a b := a.1 = b.1 ∧ G.Adj a.2 b.2
  symm := by
    refine ⟨?_⟩
    intro a b h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    refine ⟨?_⟩
    intro a h
    exact G.ne_of_adj h.2 rfl

instance {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    DecidableRel (DisjointUnion G t).Adj :=
  fun a b => inferInstanceAs (Decidable (a.1 = b.1 ∧ G.Adj a.2 b.2))

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (lam : ℝ), 0 ≤ lam →
    IndPoly lam (DisjointUnion G t) = (IndPoly lam G) ^ t

end Audit.A3613s14
