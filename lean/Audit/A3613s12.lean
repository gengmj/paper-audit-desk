import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s12

def indepPoly {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) : ℝ :=
  ∑ I ∈ Finset.univ.filter (fun I : Finset V => ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b), lam ^ I.card

def Kdd (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) where
  Adj x y := x.isLeft ≠ y.isLeft
  symm := ⟨@fun x y h => Ne.symm h⟩
  loopless := ⟨@fun x h => h rfl⟩

instance (d : ℕ) : DecidableRel (Kdd d).Adj := fun x y => inferInstanceAs (Decidable (x.isLeft ≠ y.isLeft))

def claim_1 : Prop :=
  ∀ (N d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ),
    Fintype.card V = N →
    (∀ v : V, G.degree v = d) →
    0 ≤ lam →
    indepPoly G lam ≤ (indepPoly (Kdd d) lam) ^ ((N : ℝ) / (2 * (d : ℝ))) ∧
    (indepPoly (Kdd d) lam) ^ ((N : ℝ) / (2 * (d : ℝ))) =
      (2 * (1 + lam) ^ d - 1) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s12
