import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s8

def sizeN {V : Type} [Fintype V] [LinearOrder V]
    (Adj : V → V → Prop) [DecidableRel Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => Adj p.1 p.2 ∧ p.1 < p.2).card

noncomputable def specRad {V : Type} [Fintype V] [DecidableEq V]
    (Adj : V → V → Prop) [DecidableRel Adj] : ℝ :=
  let A : Matrix V V ℝ := Matrix.of fun u v => if Adj u v then (1 : ℝ) else 0
  if h : Matrix.IsHermitian A then ⨆ i, h.eigenvalues i else 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (Adj : Fin n → Fin n → Prop) [DecidableRel Adj],
  (∀ u v : Fin n, Adj u v → Adj v u) →
  (∀ v : Fin n, ¬ Adj v v) →
  2 * (sizeN Adj : ℝ) / (n : ℝ) ≤ specRad Adj

end Audit.A3649s8
