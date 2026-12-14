import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s6

def IsSubgaussian {Ω : Type*} (E : (Ω → ℝ) → ℝ) (Y : Ω → ℝ) (τ : ℝ) : Prop :=
  ∀ lam : ℝ, E (fun w => Real.exp (lam * Y w)) ≤ Real.exp (lam ^ 2 * τ ^ 2 / 2)
def VarE {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X : Ω → ℝ) : ℝ :=
  E (fun w => (X w - E X) ^ 2)
def claim_1 : Prop :=
  ∀ (Ω : Type*) (E : (Ω → ℝ) → ℝ) (X Y : Ω → ℝ) (τ : ℝ),
    0 < τ → τ ≤ 1 / 3 → IsSubgaussian E Y τ →
    (E (fun w => X w * Real.exp (Y w)) ≤ E X + Real.sqrt (E (fun w => X w ^ 2)) * (τ + 3 * τ ^ 2)) ∧
    (E X + Real.sqrt (E (fun w => X w ^ 2)) * (τ + 3 * τ ^ 2) ≤ E X + (Real.sqrt (VarE E X) + E X) * (τ + 3 * τ ^ 2))

end Audit.A3633s6
