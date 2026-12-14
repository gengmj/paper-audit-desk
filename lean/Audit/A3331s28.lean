import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s28

noncomputable def hankelIntegrand (lam : ℝ) (s z : ℂ) : ℂ :=
  z ^ (s - 1) / (1 - z) ^ (1 / (lam : ℂ))

def claim_1 : Prop :=
  ∀ (lam : ℝ) (s : ℂ) (R δ : ℝ),
    0 < lam →
    lam < 1 →
    0 < s.re →
    s.re < 1 / lam →
    0 < δ →
    δ < 1 →
    δ < R →
    (∫ x in (-R)..(-δ), hankelIntegrand lam s (x : ℂ)) +
    (∫ θ in (-Real.pi)..Real.pi,
      hankelIntegrand lam s ((δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        (Complex.I * (δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) +
    (∫ x in (-δ)..(-R), hankelIntegrand lam s (x : ℂ))
    =
    (∫ t in R..δ,
      (t : ℂ) ^ (s - 1) * Complex.exp (-Complex.I * (Real.pi : ℂ) * s) /
        (1 + (t : ℂ)) ^ (1 / (lam : ℂ))) +
    (∫ θ in (-Real.pi)..Real.pi,
      Complex.I * (R : ℂ) ^ s * Complex.exp (Complex.I * s * (θ : ℂ)) /
        (1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (1 / (lam : ℂ))) +
    (∫ t in δ..R,
      (t : ℂ) ^ (s - 1) * Complex.exp (Complex.I * (Real.pi : ℂ) * s) /
        (1 + (t : ℂ)) ^ (1 / (lam : ℂ)))

end Audit.A3331s28
