import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s50

def SimultaneouslyDiagonalizable {k : Type*} [Fintype k] [DecidableEq k]
    (A B : Matrix k k ℂ) : Prop :=
  ∃ S T : Matrix k k ℂ, S * T = 1 ∧ T * S = 1 ∧
    ∃ d₁ d₂ : k → ℂ,
      T * A * S = Matrix.diagonal d₁ ∧
      T * B * S = Matrix.diagonal d₂

def claim_1 : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ),
    SimultaneouslyDiagonalizable
      (Matrix.kronecker A (1 : Matrix (Fin n) (Fin n) ℂ))
      (Matrix.kronecker (1 : Matrix (Fin m) (Fin m) ℂ) B)

end Audit.A3636s50
