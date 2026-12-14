import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s19

def InfOften {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) (j i : Fin m) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 0 < a k i j

def WeightsRule {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    (∀ k : ℕ, ∀ i : Fin m, η ≤ a k i i) ∧
    (∀ k : ℕ, ∀ i j : Fin m, 0 < a k i j → η ≤ a k i j)

def DoublyStochastic {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  (∀ k : ℕ, ∀ i : Fin m, (∀ j : Fin m, 0 ≤ a k i j) ∧ ∑ j : Fin m, a k i j = 1) ∧
  (∀ k : ℕ, ∀ j : Fin m, ∑ i : Fin m, a k i j = 1)

def ConnectedAssumption {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∀ i j : Fin m, Relation.ReflTransGen (fun u v : Fin m => InfOften a u v) i j

def BoundedAssumption {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧
    ∀ j i : Fin m, InfOften a j i →
      ∀ k₀ : ℕ, ∃ t : ℕ, k₀ ≤ t ∧ t < k₀ + B ∧ 0 < a t i j

def GeneratedUniform {m n : ℕ}
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ, ∀ i : Fin m,
    x (k + 1) i ∈ X i ∧
    ∀ y : EuclideanSpace ℝ (Fin n), y ∈ X i →
      ‖((m : ℝ)⁻¹ • ∑ j : Fin m, x k j) - x (k + 1) i‖ ≤
        ‖((m : ℝ)⁻¹ • ∑ j : Fin m, x k j) - y‖

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m →
  ∀ (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (a : ℕ → Fin m → Fin m → ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ i : Fin m, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i)) →
    (∃ xbar : EuclideanSpace ℝ (Fin n), ∃ δ : ℝ,
      0 < δ ∧ Metric.closedBall xbar δ ⊆ ⋂ i : Fin m, X i) →
    WeightsRule a →
    DoublyStochastic a →
    ConnectedAssumption a →
    BoundedAssumption a →
    (∀ k : ℕ, ∀ i j : Fin m, a k i j = (m : ℝ)⁻¹) →
    GeneratedUniform X x →
    ∃ xbar : EuclideanSpace ℝ (Fin n), ∃ δ : ℝ,
      0 < δ ∧ Metric.closedBall xbar δ ⊆ ⋂ i : Fin m, X i ∧
      ∃ xtilde : EuclideanSpace ℝ (Fin n),
        xtilde ∈ ⋂ i : Fin m, X i ∧
        (∀ i : Fin m, Filter.Tendsto (fun k : ℕ => x k i) Filter.atTop (nhds xtilde)) ∧
        ∀ k : ℕ,
          ∑ i : Fin m, ‖x k i - xtilde‖ ^ 2 ≤
            (1 - 1 / (4 * ((δ⁻¹ * ∑ i : Fin m, ‖x 0 i - xbar‖) ^ 2))) ^ k *
              ∑ i : Fin m, ‖x 0 i - xtilde‖ ^ 2

end Audit.A3619s19
