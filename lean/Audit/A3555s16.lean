import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s16

def sector (p a b : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x - p = s • a + t • b}

def claim_1 : Prop :=
  ∀ n : ℕ, 6 ∣ n → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
    ∃ p : EuclideanSpace ℝ (Fin 2),
    ∃ r : ZMod 6 → EuclideanSpace ℝ (Fin 2),
    ∃ S : ZMod 6 → Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ i, r i ≠ 0) ∧
      (∀ i, r (i + 3) = - r i) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ∃ i, x ∈ sector p (r i) (r (i + 1))) ∧
      (∀ i, S i ⊆ P ∧ (S i).card = n / 6 ∧ ∀ x ∈ S i, x ∈ sector p (r i) (r (i + 1))) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j))

end Audit.A3555s16
