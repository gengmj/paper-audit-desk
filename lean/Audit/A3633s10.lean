import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s10

abbrev Database := ℝ → ℝ

def Adjacent (x y : Database) : Prop :=
  ∃ i : ℕ, x i ≠ y i ∧ ∀ j : ℕ, j ≠ i → x j = y j

structure Mechanism where
  outputDensity : Database → ℝ → ℝ
  privacyLossMean : Database → Database → ℝ
  centeredMGF : Database → Database → ℝ → ℝ

structure GaussianMechanism where
  mechanism : Mechanism
  query : Database → ℝ
  sensitivity : ℝ
  noiseMagnitude : ℝ
  gaussianOutput : ∀ d x,
    mechanism.outputDensity d x =
      if 0 < noiseMagnitude then
        Real.exp (-((x - query d) ^ 2) / (2 * noiseMagnitude ^ 2)) /
          (noiseMagnitude * Real.sqrt (2 * Real.pi))
      else
        0

def SubGaussianDivergence
    (M : Mechanism) (x y : Database) (mu tau : ℝ) : Prop :=
  M.privacyLossMean x y ≤ mu ∧
    ∀ t : ℝ,
      M.centeredMGF x y t ≤ Real.exp (t ^ 2 * tau ^ 2 / 2)

def ConcentratedDifferentiallyPrivate
    (M : Mechanism) (mu tau : ℝ) : Prop :=
  ∀ x y : Database, Adjacent x y → SubGaussianDivergence M x y mu tau

def claim_1 : Prop :=
  ∀ G : GaussianMechanism, ∀ s : ℕ,
    0 < G.noiseMagnitude →
      ConcentratedDifferentiallyPrivate
        G.mechanism
        ((s * G.sensitivity / G.noiseMagnitude) ^ 2 / 2)
        (s * G.sensitivity)

end Audit.A3633s10
