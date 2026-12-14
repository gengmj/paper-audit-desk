import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s17

noncomputable def inn {X : Type} [Fintype X] (f g : X → ℝ) : ℝ :=
  (∑ x, f x * g x) / (Fintype.card X : ℝ)
noncomputable def claim_1 : Prop :=
  ∀ {X : Type} [Fintype X] (Γ Δ : Set (X → ℝ)),
    IsClosed Γ → IsClosed Δ →
    (∀ φ ∈ Γ, -φ ∈ Γ) → (∀ φ ∈ Δ, -φ ∈ Δ) →
    ((∀ ν : X → ℝ, ∀ b : ℝ, (∀ ψ ∈ Δ, |inn ν ψ| ≤ b) → ∀ φ ∈ Γ, |inn ν φ| ≤ b) ↔
      Γ ⊆ convexHull ℝ Δ)

end Audit.A3450s17
