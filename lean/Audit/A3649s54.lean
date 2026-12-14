import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s54

def CommonCount {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card

def IsFriendship {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) : Prop :=
  (∀ v, v ≠ c → G.Adj c v) ∧ (∀ v, v ≠ c → G.degree v = 2) ∧
  (∀ u v, u ≠ c → v ≠ c → u ≠ v → G.Adj u v → (∃ w, w ≠ c ∧ w ≠ u ∧ w ≠ v ∧ G.Adj u w ∧ G.Adj v w ∧ ∀ z, z ≠ c → z ≠ u → z ≠ v → ¬ (G.Adj u z ∧ G.Adj v z)))

def ConditionII {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k l Δ n : ℕ) : Prop :=
  ((Δ : ℤ) ^ 2 - (Δ : ℤ) * ((k : ℤ) - (l : ℤ) + 1) > (l : ℤ) * ((n : ℤ) - 1)) ∧
  (∀ u v, u ≠ v → G.Adj u v → (CommonCount G u v : ℤ) = (k : ℤ)) ∧
  (∀ u v, u ≠ v → ¬ G.Adj u v → (CommonCount G u v : ℤ) = (l : ℤ)) ∧
  (∀ v, G.degree v ≤ Δ) ∧ (∃ v, G.degree v = Δ) ∧ Fintype.card V = n

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (n : ℕ),
    IsFriendship G c →
    Fintype.card V = n →
    5 ≤ n →
    (∃ u v, G.degree u ≠ G.degree v) →
    ∃ k l Δ : ℕ, k ≤ l ∧ ConditionII G k l Δ n

end Audit.A3649s54
