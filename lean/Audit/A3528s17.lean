import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s17

def claim_1 : Prop :=
  ∀ (n d : ℕ) (t : ℝ)
    (θ : Fin (d + 1) → ℝ)
    (P Q : Fin (d + 1) → Fin (d + 1) → ℝ)
    (E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ),
    ∀ ℓ : Fin (d + 1),
      M * E ℓ =
        (∑ k : Fin (d + 1),
          (1 / (n : ℂ) ^ 2) *
          (∑ r : Fin (d + 1),
            Complex.exp (Complex.I * (θ r : ℂ) * (t : ℂ)) * (Q k r : ℂ)) *
          (∑ j : Fin (d + 1),
            star (Complex.exp (Complex.I * (θ j : ℂ) * (t : ℂ))) * (Q k j : ℂ)) *
          (P ℓ k : ℂ)) • E ℓ

end Audit.A3528s17
