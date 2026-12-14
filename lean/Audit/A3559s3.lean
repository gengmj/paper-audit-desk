import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3559s3

def PolynomialFun (f : ℂ → ℂ) : Prop :=
  ∃ p : Polynomial ℂ, ∀ x : ℂ, f x = p.eval x

def claim_1 : Prop :=
  ∀ (Q Qtilde : ℂ → ℂ) (L : ℕ) (hbar : ℂ),
    PolynomialFun Q →
    PolynomialFun Qtilde →
    (∃ c : ℂ, c ≠ 0 ∧ ∀ x : ℂ,
      x ^ L =
        c * (Q (x + hbar / 2) * Qtilde (x - hbar / 2) -
             Q (x - hbar / 2) * Qtilde (x + hbar / 2))) →
    ∃ T : Polynomial ℂ, ∃ d e : ℂ, d ≠ 0 ∧ e ≠ 0 ∧
      (∀ x : ℂ,
        T.eval x =
          d * (Q (x + hbar) * Qtilde (x - hbar) -
               Q (x - hbar) * Qtilde (x + hbar))) ∧
      (∀ x : ℂ,
        (x + hbar) ^ L * Q (x - hbar / 2) +
        (x - hbar) ^ L * Q (x + hbar / 2) =
          e * (T.eval x * Q x))

end Audit.A3559s3
