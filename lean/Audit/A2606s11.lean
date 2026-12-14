import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2606s11

def IsTernaryMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, W i j = 1 ∨ W i j = -1 ∨ W i j = 0

def IsWeighingMatrix {n : ℕ} (k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsTernaryMatrix W ∧ W * W.transpose = (k : ℤ) • 1

def IsRealWeighingMatrix {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1 ∨ M i j = 0) ∧ M * M.transpose = (k : ℝ) • 1

def AreUnbiased {n : ℕ} (k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsWeighingMatrix k W1 ∧ IsWeighingMatrix k W2 ∧
    IsRealWeighingMatrix k
      (fun i j => (Real.sqrt (k : ℝ))⁻¹ * ((W1 * W2.transpose) i j : ℝ))

def AreMutuallyUnbiased {f n : ℕ} (k : ℕ) (W : Fin f → Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i, IsWeighingMatrix k (W i)) ∧ ∀ i j, i ≠ j → AreUnbiased k (W i) (W j)

def claim_1 : Prop :=
  ∀ f n k : ℕ, 2 ≤ f → 1 < n → 0 < k →
    (∃ W : Fin f → Matrix (Fin n) (Fin n) ℤ, AreMutuallyUnbiased k W) →
    (f : ℝ) ≤ (((n : ℝ) - 1) * ((n : ℝ) + 4)) / 6 ∧
      (0 < 3 * (k : ℝ) - ((n : ℝ) + 2) →
        (f : ℝ) ≤ ((k : ℝ) * ((n : ℝ) - 1)) / (3 * (k : ℝ) - ((n : ℝ) + 2)))

end Audit.A2606s11
