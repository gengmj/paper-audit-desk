import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s53

def CommonCount {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card

def IsStar {V : Type} (G : SimpleGraph V) (c : V) : Prop :=
  (∀ v, v ≠ c → G.Adj c v) ∧ (∀ u v, u ≠ c → v ≠ c → ¬ G.Adj u v)

def ConditionII {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k l Δ n : ℕ) : Prop :=
  ((Δ : ℤ) ^ 2 - (Δ : ℤ) * ((k : ℤ) - (l : ℤ) + 1) > (l : ℤ) * ((n : ℤ) - 1)) ∧
  (∀ u v, u ≠ v → G.Adj u v → (CommonCount G u v : ℤ) = (k : ℤ)) ∧
  (∀ u v, u ≠ v → ¬ G.Adj u v → (CommonCount G u v : ℤ) = (l : ℤ)) ∧
  (∀ v, G.degree v ≤ Δ) ∧ (∃ v, G.degree v = Δ) ∧ Fintype.card V = n

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (n : ℕ),
    IsStar G c →
    Fintype.card V = n →
    3 ≤ n →
    (∃ u v, G.degree u ≠ G.degree v) →
    ∃ k l Δ : ℕ, k ≤ l ∧ ConditionII G k l Δ n

end Audit.A3649s53
