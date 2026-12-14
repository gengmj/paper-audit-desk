import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s19

noncomputable def indCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {s : Set V // ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ G.Adj u v}

def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (N d : ℕ) (G : SimpleGraph (Fin N)),
    (∀ v, Nat.card (G.neighborSet v) = d) → 0 < d →
    (indCount G : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) / 2 *
      (1 + 1 / (d : ℝ) + C / (d : ℝ) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ))))

end Audit.A3613s19
