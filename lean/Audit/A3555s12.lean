import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s12

noncomputable def RaySet (q v : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x = q + t • v}

noncomputable def ExposedRay (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin 2))) (q v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ((Set.ncard {e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | e.1 ∈ P ∧ e.2 ∈ P ∧ (RaySet q v ∩ segment ℝ e.1 e.2).Nonempty} : ℕ) : ℝ) < (n : ℝ) ^ 2 / 9

noncomputable def claim_1 : Prop :=
  ∀ n : ℕ, ∀ P : Set (EuclideanSpace ℝ (Fin 2)), Set.ncard P = n →
    ∃ q : EuclideanSpace ℝ (Fin 2), ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ¬ ExposedRay n P q v

end Audit.A3555s12
