import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s3

open MeasureTheory
def claim_1 : Prop :=
  ∀ (N n : ℕ) (θ θhat : ℕ → ℝ),
    1 ≤ n →
    ∀ (Pbar : ((Fin N → ℝ) → ℝ) → ((Fin N → ℝ) → ℝ))
      (Kbar : ((ℕ → ℕ → ℝ) → ℝ) → ((Fin N → ℝ) → ℝ))
      (Pi : ((ℕ → ℕ → ℝ) → ℝ) → ((ℕ → ℕ → ℝ) → ℝ)),
      ∀ f : (ℕ → ℕ → ℝ) → ℝ, Pbar (Kbar f) = Kbar (Pi f)

end Audit.A3546s3
