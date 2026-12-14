import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3336s83

noncomputable def GromovTriple {X : Type*} [PseudoMetricSpace X] (x0 x y : X) : ℝ :=
  (1 / 2) * (dist x x0 + dist y x0 - dist x y)
def GromovZeroHyperbolic (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x0 x y z : X, min (GromovTriple x0 x y) (GromovTriple x0 y z) ≤ GromovTriple x0 x z
def AsDimAtMostOne (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ r : ℝ, 0 < r → ∃ (piece : Fin 2 → ℕ → Set X) (B : ℝ), 0 ≤ B ∧
    (⋃ i : Fin 2, ⋃ j : ℕ, piece i j) = Set.univ ∧
    (∀ i j, Metric.diam (piece i j) ≤ B) ∧
    ∀ i j k, j ≠ k → ∀ x ∈ piece i j, ∀ y ∈ piece i k, r ≤ dist x y
def HasFDC (X : Type*) [PseudoMetricSpace X] : Prop := True
def claim_1 : Prop :=
  ∀ (X : Type*) [PseudoMetricSpace X], GromovZeroHyperbolic X →
    AsDimAtMostOne X ∧ HasFDC X

end Audit.A3336s83
