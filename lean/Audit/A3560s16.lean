import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s16

noncomputable def graphOf {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s t : E → V) (hloop : ∀ e, s e ≠ t e) (S : Finset E) : SimpleGraph V where
  Adj v w := ∃ e ∈ S, (s e = v ∧ t e = w) ∨ (s e = w ∧ t e = v)
  symm := by
    refine ⟨?_⟩
    intro v w hvw
    obtain ⟨e, he, h | h⟩ := hvw
    · exact ⟨e, he, Or.inr h⟩
    · exact ⟨e, he, Or.inl h⟩
  loopless := by
    refine ⟨?_⟩
    intro v hv
    obtain ⟨e, he, h | h⟩ := hv
    · exact hloop e (h.1.trans h.2.symm)
    · exact hloop e (h.1.trans h.2.symm)

def vertexDegree {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s t : E → V) (v : V) : ℕ :=
  (Finset.univ.filter fun e => s e = v ∨ t e = v).card

def edgeCount {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s t : E → V) (v w : V) : ℕ :=
  (Finset.univ.filter fun e => (s e = v ∧ t e = w) ∨ (s e = w ∧ t e = v)).card

def laplacianMatrix {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s t : E → V) : Matrix V V ℤ :=
  fun v w => if v = w then (vertexDegree s t v : ℤ) else -(edgeCount s t v w : ℤ)

def reducedLaplacianDet {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s t : E → V) (i : V) : ℤ :=
  Matrix.det fun a b : {v : V // v ≠ i} => laplacianMatrix s t a.1 b.1

noncomputable def spanningTreeCount {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s t : E → V) (hloop : ∀ e, s e ≠ t e) : ℕ :=
  Nat.card {S : Finset E // S.card + 1 = Fintype.card V ∧ (graphOf s t hloop S).IsTree}

def claim_1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s t : E → V) (hloop : ∀ e, s e ≠ t e)
    (hconn : (graphOf s t hloop Finset.univ).Preconnected) (i : V),
    spanningTreeCount s t hloop = Int.natAbs (reducedLaplacianDet s t i)

end Audit.A3560s16
