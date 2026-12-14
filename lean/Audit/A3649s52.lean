import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s52

def claim_1 : Prop :=
  ∀ (n d k l : ℕ) (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Bool),
    0 ≤ k → k ≤ l →
    Fintype.card V = n →
    (∀ u v : V, adj u v = adj v u) →
    (∀ u : V, adj u u = false) →
    (∀ u : V, (Finset.univ.filter (fun v => adj u v = true)).card = d) →
    (∀ u v : V, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = k) →
    (∀ u v : V, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = l) →
    d ^ 2 - d * (k - l + 1) > l * (n - 1) ∧
    (∀ u v : V, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = k) ∧
    (∀ u v : V, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = l)

end Audit.A3649s52
