import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s43

def ceilDivNat (k r : ℕ) : ℕ :=
  (k + r - 1) / r

def claim_1 : Prop :=
  ∀ {k r ℓ : ℕ} (s t : ℕ → ℕ),
    0 < r →
    0 < k →
    0 < ℓ →
    (∑ i ∈ Finset.range ℓ, t i) = k →
    (∀ i, i < ℓ → t i ≤ r) →
    ℓ ≥ ceilDivNat k r →
    (∀ i, i + 1 < ℓ → s i ≤ r + 1 ∧ t i + 1 ≤ s i) →
    1 ≤ t (ℓ - 1) →
    t (ℓ - 1) ≤ s (ℓ - 1) →
    ((∑ i ∈ Finset.range (ℓ - 1), t i : ℕ) : ℤ) ≤ (k : ℤ) - 2 →
    (((∑ i ∈ Finset.range ℓ, s i : ℕ) : ℤ) ≥
        (∑ i ∈ Finset.range (ℓ - 1), ((t i : ℤ) + 1)) + (t (ℓ - 1) : ℤ) ∧
      (∑ i ∈ Finset.range (ℓ - 1), ((t i : ℤ) + 1)) + (t (ℓ - 1) : ℤ) =
        (k : ℤ) + (ceilDivNat k r : ℤ) - 2)

end Audit.A3713s43
