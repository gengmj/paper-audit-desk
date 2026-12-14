import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s27

def claim_1 : Prop :=
  ∀ (n m k : ℕ) (X : Fin m → Fin n → ℝ) (y : Fin n → ℝ)
    (βhat : ℕ → Fin m → ℝ) (μhat : ℕ → Fin n → ℝ),
    (∑ i, y i = 0) →
    (∀ j, ∑ i, X j i = 0) →
    (∀ j, ∑ i, (X j i) ^ 2 = 1) →
    LinearIndependent ℝ X →
    k ≤ m →
    (∀ t i, μhat t i = ∑ j, X j i * βhat t j) →
    (∀ j, βhat 0 j = 0) →
    (∀ t, t < k → ∃ j0 : Fin m,
      βhat t j0 = 0 ∧ βhat (t + 1) j0 ≠ 0 ∧
      ∀ j, j ≠ j0 → (βhat (t + 1) j ≠ 0 ↔ βhat t j ≠ 0)) →
    (Finset.univ.filter (fun j => βhat k j ≠ 0)).card = k

end Audit.A3358s27
