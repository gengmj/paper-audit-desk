import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s15

noncomputable def indepFinset (V : Type*) [Fintype V] (G : SimpleGraph V) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun s => ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b)
    (Classical.decPred _) Finset.univ

noncomputable def numIndep (V : Type*) [Fintype V] (G : SimpleGraph V) : ℕ :=
  (indepFinset V G).card

noncomputable def indepPoly (V : Type*) [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ s ∈ indepFinset V G, lam ^ s.card

noncomputable def degreeAt (V : Type*) [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (@Finset.filter V (fun w => G.Adj v w) (Classical.decPred _) Finset.univ).card

def kddAdj (d : ℕ) : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → Prop
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | _, _ => False

def kdd (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) := SimpleGraph.fromRel (kddAdj d)

def unionAdj (d t : ℕ) :
    (Fin t × (Fin d ⊕ Fin d)) → (Fin t × (Fin d ⊕ Fin d)) → Prop
  | (i, v), (j, w) => i = j ∧ kddAdj d v w

def unionKdd (d t : ℕ) : SimpleGraph (Fin t × (Fin d ⊕ Fin d)) :=
  SimpleGraph.fromRel (unionAdj d t)

def claim_1 : Prop :=
  ∀ (N d : ℕ), 1 ≤ d → 2 * d ∣ N →
    let t := N / (2 * d)
    let G := unionKdd d t
    Fintype.card (Fin t × (Fin d ⊕ Fin d)) = N ∧
    (∀ v, degreeAt _ G v = d) ∧
    numIndep _ G = (2 ^ (d + 1) - 1) ^ t ∧
    (∀ lam : ℝ, 0 ≤ lam → indepPoly _ G lam = (2 * (1 + lam) ^ d - 1) ^ t)

end Audit.A3613s15
