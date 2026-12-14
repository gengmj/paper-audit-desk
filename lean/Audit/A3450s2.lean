import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s2

noncomputable def inn {Y : Type} [Fintype Y] (f g : Y → ℝ) : ℝ :=
  (∑ y, f y * g y) / (Fintype.card Y : ℝ)
noncomputable def claim_1 : Prop :=
  ∀ {Y : Type} [Fintype Y] (K L : Set (Y → ℝ)),
    IsClosed K → IsClosed L → Convex ℝ K → Convex ℝ L →
    0 ∈ K → 0 ∈ L →
    ∀ f : Y → ℝ, (∀ g ∈ K, ∀ h ∈ L, g + h ≠ f) →
      ∃ φ : Y → ℝ, 1 < inn f φ ∧ (∀ g ∈ K, inn g φ ≤ 1) ∧ ∀ h ∈ L, inn h φ ≤ 1

end Audit.A3450s2
