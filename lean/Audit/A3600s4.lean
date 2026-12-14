import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3600s4

noncomputable def signVecs (n : ℕ) : Finset (Fin n → ℝ) :=
  Fintype.piFinset (fun _ => ({1, -1} : Finset ℝ))

noncomputable def probDistZero (n : ℕ) (W : Submodule ℝ (Fin n → ℝ)) : ℝ :=
  ((signVecs n).filter (fun x => Metric.infDist x (W : Set (Fin n → ℝ)) = 0)).card /
    (signVecs n).card

def claim_1 : Prop :=
  ∀ (n d : ℕ) (W : Submodule ℝ (Fin n → ℝ)),
    Module.finrank ℝ ↥W = d → 0 ≤ d → d < n →
    probDistZero n W ≤ (2 : ℝ) ^ ((d : ℤ) - (n : ℤ))

end Audit.A3600s4
