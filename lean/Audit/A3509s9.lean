import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3509s9

open Polynomial Finset

noncomputable def DeltaSteps (K : Type) [Field K] (W : ℕ → Polynomial K) (ω : ℕ → K)
    (d : ℕ → K) : ℕ → ℕ → ℕ → Polynomial K
  | 0, i, m => C (d m)
  | s + 1, i, m =>
      DeltaSteps K W ω d s (i + 1) m +
        (C ((W i).eval (ω (2 ^ i)))⁻¹ * W i) *
          DeltaSteps K W ω d s (i + 1) (m + 2 ^ i)

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] (t h : ℕ) (hh : h = 2 ^ t)
    (W : ℕ → Polynomial K) (ω : ℕ → K) (d : ℕ → K) (i m : ℕ),
    i ≤ t → Nat.log 2 h = t → m < h →
    (DeltaSteps K W ω d (t - i) i m).natDegree ≤ h / 2 ^ i - 1

end Audit.A3509s9
