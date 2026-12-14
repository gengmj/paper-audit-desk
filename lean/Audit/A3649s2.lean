import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s2

def num_cliques (n r : ℕ) : (Finset (Finset (Fin n))) → ℕ := fun S => S.card

def claim_1 : Prop :=
  ∀ (n r : ℕ) (hn : n ≥ r) (hr : r ≥ 2) (μ : ℝ) (k : ℕ → ℝ),
  (∀ v : ℕ, 2 ≤ v → v ≤ r → k v = ((Finset.filter (fun S => S.card = v) (Finset.powerset (Finset.univ : Finset (Fin n)))).card : ℝ)) →
  μ ^ r ≤ ∑ s ∈ Finset.Icc 2 r, ((s : ℝ) - 1) * k s * μ ^ (r - s)

end Audit.A3649s2
