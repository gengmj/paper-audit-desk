import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s1

def IsIntersectionArray (d : ℕ) (b c : ℕ → ℕ) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V),
    G.Connected ∧
    (∀ u v : V, G.dist u v ≤ d) ∧
    (∀ i : ℕ, ∀ u v : V, G.dist u v = i → i ≤ d → 1 ≤ i →
      Nat.card {w // G.Adj v w ∧ G.dist u w = i - 1} = c i) ∧
    (∀ i : ℕ, ∀ u v : V, G.dist u v = i → i < d →
      Nat.card {w // G.Adj v w ∧ G.dist u w = i + 1} = b i)

def claim_1 : Prop :=
  ∀ (d : ℕ) (b c : ℕ → ℕ),
    IsIntersectionArray d b c →
    b 0 > b 1 ∧
    (∀ i : ℕ, 1 ≤ i → i < d - 1 → b (i + 1) ≤ b i) ∧
    0 < b (d - 1) ∧
    c 1 = 1 ∧
    (∀ i : ℕ, 1 ≤ i → i < d → c i ≤ c (i + 1)) ∧
    c d ≤ b 0

end Audit.A3528s1
