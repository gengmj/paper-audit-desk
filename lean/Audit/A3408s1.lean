import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s1

noncomputable def eChar (α : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I
noncomputable def shortSumZ (f : ℤ → ℂ) (x H α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc ⌈x⌉ ⌊x + H⌋, f n * eChar α n
noncomputable def corrZ (f : ℤ → ℂ) (h : ℤ) : ℂ :=
  ∑' n : ℤ, f n * star (f (n + h))
def claim_1 : Prop :=
  ∀ f : ℤ → ℂ, Set.Finite (Function.support f) → ∀ H : ℝ, 0 < H →
    (∫ α in (0 : ℝ)..1, (∫ x : ℝ, ‖shortSumZ f x H α‖ ^ 2) ^ 2) =
      ∑ h ∈ Finset.Icc ⌈-H⌉ ⌊H⌋, (H - |(h : ℝ)|) ^ 2 * ‖corrZ f h‖ ^ 2

end Audit.A3408s1
