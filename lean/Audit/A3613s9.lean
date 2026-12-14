import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s9

def weightedIndepSum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (O E : Finset V) (lam mu : ℝ) : ℝ :=
  ∑ I ∈ Finset.univ.filter (fun I : Finset V => ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v), mu ^ (I ∩ O).card * lam ^ (I ∩ E).card

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (N d : ℕ),
    Fintype.card V = N →
    (∀ v : V, G.degree v = d) →
    ∀ (O E : Finset V),
      O ∪ E = Finset.univ →
      Disjoint O E →
      (∀ u ∈ O, ∀ v ∈ O, ¬ G.Adj u v) →
      (∀ u ∈ E, ∀ v ∈ E, ¬ G.Adj u v) →
      ∀ (lam mu : ℝ), lam ≥ 0 → mu ≥ 0 →
        weightedIndepSum G O E lam mu ≤ ((1 + mu) ^ d + (1 + lam) ^ d - 1) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s9
