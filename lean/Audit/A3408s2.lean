import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s2

def liouvilleRenormalizationError (X : ℝ) (t t₁ : ℝ) (f gJ : ℕ → ℂ) : Prop :=
  ∃ C > 0, ∃ E : ℂ,
    E = ∑ n ∈ Finset.range (Nat.floor X + 1),
      gJ n * f n * Complex.exp (-(t : ℂ) * Complex.log (n : ℂ)) -
      Complex.exp ((t - t₁) * Complex.log (X : ℂ)) /
        (1 + (t - t₁) * Complex.I) *
        ∑ n ∈ Finset.range (Nat.floor X + 1),
          gJ n * f n * Complex.exp (-(t₁ : ℂ) * Complex.log (n : ℂ)) ∧
    ‖E‖ ≤ C * X / Real.log X ^ (1 / 10)

def claim_1 : Prop :=
  ∀ (X : ℝ) (t t₁ : ℝ) (J : ℕ) (I : Finset ℕ) (f gJ : ℕ → ℂ),
    1 < X → t ∈ Set.Ioo (-X) X →
    I ⊆ Finset.Icc 1 J →
    liouvilleRenormalizationError X t t₁ f gJ

end Audit.A3408s2
