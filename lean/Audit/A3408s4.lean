import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s4

noncomputable def D2val (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊X⌋₊ + 1)), (1 - (f p * star (g p)).re) / (p : ℝ)
noncomputable def Ddistval (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  (D2val f g X) ^ ((1 : ℝ) / 2)
noncomputable def Mval (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  ⨅ t ∈ Set.Icc (-X) X, (Ddistval f (fun n => Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) X) ^ 2
noncomputable def IsOneBddMult (f : ℕ → ℂ) : Prop :=
  (∀ n, ‖f n‖ ≤ 1) ∧ f 1 = 1 ∧ ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n
noncomputable def shortSumC (f : ℕ → ℂ) (x h : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), if x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + h then f n else 0
def claim_1 : Prop :=
  ∀ f : ℕ → ℂ, IsOneBddMult f → ∃ C : ℝ, 0 ≤ C ∧ ∀ X h : ℝ, 10 ≤ h → h ≤ X →
    (1 / X) * (∫ x in X..(2 * X), ‖((h : ℂ)⁻¹ * shortSumC f x h)‖ ^ 2) ≤
      C * (Real.exp (-(Mval f X)) * Mval f X + (Real.log (Real.log h)) ^ 2 / (Real.log h) ^ 2 + 1 / (Real.log X) ^ ((1 : ℝ) / 50))

end Audit.A3408s4
