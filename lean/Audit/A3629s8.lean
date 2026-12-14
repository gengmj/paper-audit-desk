import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s8

def outerC {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (u i * v j : ℂ)

def quadC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℝ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, (v i : ℂ) * M i j * (u j : ℂ)

def claim_1 : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    IsUnit A.det → IsUnit (A + B).det →
    (A + B)⁻¹ = A⁻¹ - A⁻¹ * (1 + B * A⁻¹)⁻¹ * B * A⁻¹ ∧
    ∀ (Δ : ℝ) (u v : Fin n → ℝ),
      B = (Δ : ℂ) • outerC u v →
      (A + (Δ : ℂ) • outerC u v)⁻¹ =
        A⁻¹ - ((Δ : ℂ) / (1 + (Δ : ℂ) * quadC A⁻¹ u v)) •
          (A⁻¹ * outerC u v * A⁻¹)

end Audit.A3629s8
