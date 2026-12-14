import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s91

def innerR {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i
def claim_1 : Prop :=
  ∀ (n m : ℕ) (x : Fin m → Fin n → ℝ) (y mu : Fin n → ℝ)
    (Ahat Bhat : Finset (Fin m)) (uB uL : Fin n → ℝ)
    (AA AB : ℝ) (CL CS : ℝ → ℝ),
    (∀ j, ∑ i, x j i = 0) →
    (∀ j, ∑ i, (x j i) ^ 2 = 1) →
    (∑ i, y i = 0) →
    LinearIndependent ℝ x →
    Bhat ⊆ Ahat →
    Bhat.Nonempty →
    Ahat.Nonempty →
    0 < AA →
    0 < AB →
    (∑ i, (uB i) ^ 2 = 1) →
    (∑ i, (uL i) ^ 2 = 1) →
    (∀ j ∈ Bhat, innerR (x j) uB = AB) →
    (∀ j ∈ Ahat, j ∉ Bhat → AB ≤ innerR (x j) uB) →
    (∀ j ∈ Ahat, innerR (x j) uL = AA) →
    (∀ j ∈ Bhat, 0 ≤ innerR (x j) uB) →
    deriv CL 0 = -AA →
    deriv CS 0 = -AB →
    (∀ u : Fin n → ℝ, (∑ i, (u i) ^ 2 = 1) →
      ∃ j ∈ Ahat, |innerR (x j) u| ≤ AB) →
    (∀ j ∈ Ahat, AB ≤ |innerR (x j) uB|) ∧
    (∃ j ∈ Bhat, |innerR (x j) uB| = AB) ∧
    deriv CL 0 / deriv CS 0 = AA / AB

end Audit.A3358s91
