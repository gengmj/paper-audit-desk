import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s14

open scoped BigOperators
def boxSet (d : ℕ) (w : Fin d → (Fin d → ℝ)) (N : Fin d → ℝ) : Set (Fin d → ℝ) :=
  { x | ∃ m : Fin d → ℤ,
      (∀ i, -(N i) < (m i : ℝ) ∧ (m i : ℝ) < N i) ∧
      x = ∑ i, ((m i : ℝ) • w i) }
def isFullRankLattice {d : ℕ} (Γ : AddSubgroup (Fin d → ℝ)) : Prop :=
  ∃ w : Fin d → (Fin d → ℝ),
    LinearIndependent ℝ w ∧
    (∀ x : Fin d → ℝ, x ∈ Γ →
      ∃ m : Fin d → ℤ, x = ∑ i, ((m i : ℝ) • w i))
def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (B : Set (Fin d → ℝ)) (Γ : AddSubgroup (Fin d → ℝ)),
      Convex ℝ B → IsOpen B → Bornology.IsBounded B → B.Nonempty →
      (∀ x : Fin d → ℝ, x ∈ B → -x ∈ B) →
      isFullRankLattice Γ →
      ∃ (w : Fin d → (Fin d → ℝ)) (N : Fin d → ℕ),
        (∀ i, w i ∈ Γ) ∧ LinearIndependent ℝ w ∧
        (∀ i, 0 < N i) ∧
        boxSet d w (fun i => (N i : ℝ)) ⊆ B ∩ (Γ : Set (Fin d → ℝ)) ∧
        B ∩ (Γ : Set (Fin d → ℝ)) ⊆
          boxSet d w (fun i => ((d : ℝ) ^ (C * (d : ℝ))) * (N i : ℝ))

end Audit.A3562s14
