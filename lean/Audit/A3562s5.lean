import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s5

def claim_1 : Prop :=
  ∀ (V : Type) (Gr : ℕ → ℝ → Finset V) (GrMem : ℕ → ℝ → V → Prop),
    ∀ (ε1 : ℝ), 0 < ε1 →
    ∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (d : ℝ) (W : V) (m : ℕ) (PB : ℝ),
      GrMem n d W → W ∈ Gr n d →
      (2 : ℝ) ^ (-(u n * (n : ℝ))) *
        (((2 : ℝ) ^ (d - (n : ℝ))) / ε1) ^ m ≤ PB

end Audit.A3562s5
