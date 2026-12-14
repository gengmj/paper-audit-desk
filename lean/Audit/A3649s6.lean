import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s6

noncomputable def specRad {V : Type} [Fintype V] [DecidableEq V]
    (Adj : V → V → Prop) [DecidableRel Adj] : ℝ :=
  let A : Matrix V V ℝ := Matrix.of fun u v => if Adj u v then (1 : ℝ) else 0
  if h : Matrix.IsHermitian A then ⨆ i, h.eigenvalues i else 0

def claim_1 : Prop :=
  ∀ (n r : ℕ) (Adj Tadj : Fin n → Fin n → Prop) [DecidableRel Adj] [DecidableRel Tadj],
  (∀ u v : Fin n, Tadj u v ↔ u ≠ v ∧ (u : ℕ) % r ≠ (v : ℕ) % r) →
  (∃ f : Fin n → ℕ, (∀ v : Fin n, f v < r) ∧ ∀ u v : Fin n, Adj u v → f u ≠ f v) →
  specRad Adj < specRad Tadj ∨ Adj = Tadj

end Audit.A3649s6
