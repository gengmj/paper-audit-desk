import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s7

open Classical
noncomputable def fVal {n p : ℕ} (a : Fin n → ZMod p) (xi : ZMod p) : ℝ :=
  ∏ j, Real.sqrt (1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * (((a j * xi).val : ℕ) : ℝ) / (p : ℝ)))
noncomputable def gVal {n p : ℕ} (mu : ℝ) (a : Fin n → ZMod p) (xi : ZMod p) : ℝ :=
  ∏ j, ((1 - mu) + mu * Real.cos (2 * Real.pi * (((a j * xi).val : ℕ) : ℝ) / (p : ℝ)))
def claim_1 : Prop :=
  ∀ (n p : ℕ) [Fact p.Prime] (eps0 mu : ℝ),
    (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
    0 < eps0 → eps0 < 1 →
    mu = 1 / 4 - eps0 / 100 →
    ∀ (a : Fin n → ZMod p) (xi : ZMod p),
      fVal a xi ≤ (gVal mu a xi) ^ (1 / (4 * mu))

end Audit.A3562s7
