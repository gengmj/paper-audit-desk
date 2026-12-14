import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s19

noncomputable def ωc : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
noncomputable def s3 : ℂ := (Real.sqrt 3 : ℂ) * Complex.I
def claim_1 : Prop := ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.range n, (Nat.choose (3 * n) (3 * k + 1) : ℂ) * (-1 : ℂ) ^ ((k : ℤ) - 1) = 1 / 3 * ∑ j ∈ Finset.range 3, ωc ^ (2 * j) * (1 + ωc ^ j) ^ (3 * n) ∧ 1 / 3 * ∑ j ∈ Finset.range 3, ωc ^ (2 * j) * (1 + ωc ^ j) ^ (3 * n) = 1 / 3 * (ωc ^ 2 * (-3 * s3) ^ n + ωc * (3 * s3) ^ n) ∧ 1 / 3 * (ωc ^ 2 * (-3 * s3) ^ n + ωc * (3 * s3) ^ n) = (3 : ℂ) ^ (n - 1) * (ωc ^ 2 * (-s3) ^ n + ωc * s3 ^ n) ∧ ∑ k ∈ Finset.range n, (Nat.choose (3 * n) (3 * k + 2) : ℂ) * (-1 : ℂ) ^ ((k : ℤ) - 1) * 8 = -8 / 3 * ∑ j ∈ Finset.range 3, ωc ^ j * (1 + ωc ^ j) ^ (3 * n) ∧ -8 / 3 * ∑ j ∈ Finset.range 3, ωc ^ j * (1 + ωc ^ j) ^ (3 * n) = -8 * (3 : ℂ) ^ (n - 1) * (ωc * (-s3) ^ n + ωc ^ 2 * s3 ^ n))

end Audit.A3306s19
