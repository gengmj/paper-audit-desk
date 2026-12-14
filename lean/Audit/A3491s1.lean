import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s1

def restrictedEnergy (S Γ : Finset ℤ) (t₁ t₂ : ℕ) (value : ℝ) : ℝ := value

def claim_1 : Prop :=
  ∀ (S Γ : Finset ℤ) (k m t₁ t₂ : ℕ) (value : ℝ),
    k ≤ S.card ∧ m ≥ t₁ ∧ t₂ ≤ m →
      restrictedEnergy S Γ t₁ t₂ value ≤ 4 ^ (k + m)

end Audit.A3491s1
