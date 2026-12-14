import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s13

noncomputable def intDist {p : ℕ} [NeZero p] (y : ZMod p) : ℝ :=
  min ((y.val : ℝ) / (p : ℝ)) (1 - (y.val : ℝ) / (p : ℝ))

noncomputable def fVal {p n : ℕ} [NeZero p] (a : Fin n → ZMod p) (ξ : ZMod p) : ℝ :=
  ∏ j, Real.sqrt ((1 / 2) + (1 / 2) * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)))

noncomputable def spectrum {p n : ℕ} [NeZero p] (a : Fin n → ZMod p) (ε₂ : ℝ) : Finset (ZMod p) :=
  Finset.filter (fun ξ => ε₂ ≤ fVal a ξ) Finset.univ

noncomputable def lambdaNorm {p : ℕ} [NeZero p] (Λ : Finset (ZMod p)) (x : ZMod p) : ℝ :=
  Real.sqrt ((∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (intDist (x * (ξ - ξ')))^2) / ((Λ.card : ℝ)^2))

noncomputable def bohrSet {p : ℕ} [NeZero p] (Λ : Finset (ZMod p)) : Finset (ZMod p) :=
  Finset.filter (fun x => lambdaNorm Λ x ≤ 1 / 100) Finset.univ

def sumSet {p : ℕ} [NeZero p] (A : Finset (ZMod p)) : Finset (ZMod p) :=
  (A ×ˢ A).image (fun q => q.1 + q.2)

def claim_1 : Prop :=
  ∀ (n p : ℕ) [NeZero p] [Fact p.Prime] (hg : (p : ℝ) > (n : ℝ) ^ ((n : ℝ) / 2))
    (d : ℚ) (hd1 : 1 ≤ d) (hd2 : d ≤ (n : ℚ))
    (hdstep : ∃ k : ℤ, d = (k : ℚ) / (n : ℚ))
    (a : Fin n → ZMod p) (ε₂ : ℝ) (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
    (Λ : Finset (ZMod p)) (hΛ : Λ.Nonempty) (hΛdef : Λ = spectrum a ε₂),
    ∃ C : ℝ, 0 < C ∧
      C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - (d : ℝ)) ≤ ((bohrSet Λ).card : ℝ) ∧
      ((bohrSet Λ).card : ℝ) ≤ ((sumSet (bohrSet Λ)).card : ℝ) ∧
      ((sumSet (bohrSet Λ)).card : ℝ) ≤ C * (2 : ℝ) ^ ((n : ℝ) - (d : ℝ))

end Audit.A3562s13
