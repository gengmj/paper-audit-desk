import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3677s1

noncomputable def elementarySymmetricMean {n : ℕ} (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ)⁻¹ * ∑ t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ∏ i ∈ t, y i

def AttainableTuple (n : ℕ) (s : ℕ → ℝ) : Prop :=
  ∃ y : Fin n → ℝ, ∀ k ≤ n, s k = elementarySymmetricMean y k

def claim_1 : Prop :=
  ∀ (n : ℕ) (s : ℕ → ℝ), AttainableTuple n s → ∀ lam : ℝ, AttainableTuple n (fun k => lam ^ k * s k)

end Audit.A3677s1
