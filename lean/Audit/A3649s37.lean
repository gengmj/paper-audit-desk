import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s37

def EigenPred {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (mu : ℝ) : Prop :=
  ∃ x : V → ℝ, (∃ v, x v ≠ 0) ∧ ∀ v, mu * x v = ∑ u, (if G.Adj v u then x u else 0)

def IsSpectralRadius {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (mu : ℝ) : Prop :=
  EigenPred G mu ∧ ∀ nu : ℝ, EigenPred G nu → nu ≤ mu

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (mu : ℝ) (n m Δ : ℕ),
    Fintype.card V = n →
    (∑ v, G.degree v) = 2 * m →
    (∀ v, G.degree v ≤ Δ) →
    (∃ v, G.degree v = Δ) →
    (∃ u v, G.degree u ≠ G.degree v) →
    4 ≤ n →
    IsSpectralRadius G mu →
    mu - (2 * (m : ℝ) / (n : ℝ)) > 1 / ((n : ℝ) * (Δ : ℝ) + 2 * (n : ℝ))

end Audit.A3649s37
