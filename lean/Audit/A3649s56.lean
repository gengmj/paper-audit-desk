import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s56

def degOf {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℕ :=
  ∑ u : Fin n, if G.Adj v u then 1 else 0
def maxDegOf {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (degOf G)
def minDegOf {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  if h : 0 < n then
    (Finset.univ.image (degOf G)).min'
      (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩))
  else 0
def subregularG {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  maxDegOf G - minDegOf G = 1 ∧
    ∃ w : Fin n, ∀ u v : Fin n, u ≠ w → v ≠ w → degOf G u = degOf G v
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    subregularG G →
    (∃! v : Fin n, degOf G v = maxDegOf G) ∨ (∃! v : Fin n, degOf G v = minDegOf G)

end Audit.A3649s56
