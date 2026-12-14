import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2606s9

def stdInner {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * y i

def innerSet {n : ℕ} (X : Set (Fin n → ℝ)) : Set ℝ :=
  {t | ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ t = stdInner x y}

def IsWeighingMatrix (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) ∧
  W * Matrix.transpose W = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def UnbiasedPair (n k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsWeighingMatrix n k ((1 / Real.sqrt (k : ℝ)) • (W1 * Matrix.transpose W2))

def IsOrthonormalBasisSet {n : ℕ} (Y : Set (Fin n → ℝ)) : Prop :=
  (∀ x ∈ Y, stdInner x x = 1) ∧
  (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → stdInner x y = 0) ∧
  Submodule.span ℝ Y = ⊤

def claim_1 : Prop :=
  ∀ f n k : ℕ, 0 < f → 0 < n → 0 < k → 2 ≤ f →
    ((∃ S : Finset (Matrix (Fin n) (Fin n) ℝ), S.card = f ∧
      (∀ W ∈ S, IsWeighingMatrix n k W) ∧
      (∀ W1 ∈ S, ∀ W2 ∈ S, W1 ≠ W2 → UnbiasedPair n k W1 W2)) ↔
     (∃ X : Set (Fin n → ℝ), (∀ x ∈ X, stdInner x x = 1) ∧
      innerSet X = {1 / Real.sqrt (k : ℝ), -(1 / Real.sqrt (k : ℝ)), 0} ∧
      ∃ Xpart : Fin (f + 1) → Set (Fin n → ℝ),
        (∀ i, IsOrthonormalBasisSet (Xpart i)) ∧
        (⋃ i, Xpart i = X) ∧
        (∀ i j, i ≠ j → Disjoint (Xpart i) (Xpart j))))

end Audit.A2606s9
