import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s4

noncomputable def coordProb (μ : ℝ) {p : ℕ} [Fact p.Prime] (x : ZMod p) : ℝ :=
  if x = 0 then 1 - μ else if x = 1 ∨ x = -1 then μ / 2 else 0

noncomputable def YProb (n p : ℕ) [Fact p.Prime] (μ : ℝ)
    (W : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ∑ y : Fin n → ZMod p, @ite ℝ (y ∈ W) (Classical.propDecidable (y ∈ W)) (∏ i, coordProb μ (y i)) 0

def claim_1 : Prop :=
  ∀ (n d p : ℕ) (ε₀ μ : ℝ) [Fact p.Prime],
    0 ≤ d → d ≤ n → Nat.Prime p →
    (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
    0 < ε₀ → ε₀ < 1 → μ = 1 / 4 - ε₀ / 100 →
    ∀ W : Submodule (ZMod p) (Fin n → ZMod p),
      Module.finrank (ZMod p) ↥W = d →
      YProb n p μ W ≤ (1 - μ) ^ (n - d)

end Audit.A3562s4
