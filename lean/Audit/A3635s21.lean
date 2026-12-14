import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s21

open scoped Classical
def NeighbourhoodEdgeCount {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : ℕ :=
  (G.induce (G.neighborFinset v)).edgeFinset.card
def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ ζ K : ℝ, ∀ (α : Type*) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] (Δ : ℕ),
    0 < ζ → ζ ≤ c → 0 < 1 / K → 1 / K ≤ c →
    (∀ v : α, G.degree v ≤ Δ) →
    (∀ v : α, (NeighbourhoodEdgeCount G v : ℝ) ≤ ζ * (Δ : ℝ) ^ 2) →
    ∃ k : ℕ, G.Colorable k ∧ (k : ℝ) ≤ K * (Δ : ℝ) / Real.log (1 / ζ)

end Audit.A3635s21
