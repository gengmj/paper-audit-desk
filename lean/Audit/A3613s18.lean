import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s18

noncomputable def indCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card { s : Set V // ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ G.Adj u v }

noncomputable def degNat {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (G.neighborSet v)

def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (N d : ℕ) (G : SimpleGraph (Fin N)), 1 ≤ d →
    (∀ v : Fin N, degNat G v = d) →
    (indCount G : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 + C * (d : ℝ) ^ ((-1 / 10 : ℝ))) * (N : ℝ))

end Audit.A3613s18
