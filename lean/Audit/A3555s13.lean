import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s13

noncomputable def RaySet2 (q v : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x = q + t • v}

noncomputable def ConeSet2 (q u v : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = q + s • u + t • v}

noncomputable def ExposedRay2 (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin 2))) (q v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ((Set.ncard {e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | e.1 ∈ P ∧ e.2 ∈ P ∧ (RaySet2 q v ∩ segment ℝ e.1 e.2).Nonempty} : ℕ) : ℝ) < (n : ℝ) ^ 2 / 9

noncomputable def ISet2 (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin 2))) (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  {p | p.1 ∈ Metric.closedBall 0 R ∧ p.2 ∈ Metric.sphere 0 R ∧
    (ExposedRay2 n P p.1 p.2 ∨
      ∃ u v : EuclideanSpace ℝ (Fin 2), u ∈ Metric.sphere 0 R ∧ v ∈ Metric.sphere 0 R ∧
        ExposedRay2 n P p.1 u ∧ ExposedRay2 n P p.1 v ∧
        (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ p.2 = s • u + t • v) ∧
        ((Set.ncard (ConeSet2 p.1 u v ∩ P) : ℕ) : ℝ) < (n : ℝ) / 3)}

noncomputable def claim_1 : Prop :=
  ∀ n : ℕ, ∀ P : Set (EuclideanSpace ℝ (Fin 2)), Set.ncard P = n →
  ∀ R : ℝ, 0 < R → (∀ p ∈ P, p ∈ Metric.ball 0 R) →
  (∀ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ ExposedRay2 n P q v) →
  let I := ISet2 n P R
  IsOpen I ∧
    (∀ ϱ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R, (ϱ, ϱ) ∈ I) ∧
    (∀ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      let Iq := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R ∩ {ϱ | (q, ϱ) ∈ I}
      Iq.Nonempty ∧ Iq ≠ Metric.sphere 0 R ∧ IsConnected Iq)

end Audit.A3555s13
