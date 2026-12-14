import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s28

noncomputable def B1mat2 (n k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (k + 1) / (n - 1)], ![k + 1, k - (k + 1) / (n - 1)]]
noncomputable def Pval2 (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : ℝ :=
  (x - B 0 0) * (x - B 1 1) - B 0 1 * B 1 0
noncomputable def Cval2 (n k : ℝ) : ℝ :=
  k + (k + 4) / (n * (k + 3))
def claim_1 : Prop :=
  ∀ (n k : ℝ),
    n ≠ 0 →
    n - 1 ≠ 0 →
    k + 3 ≠ 0 →
    0 < n →
    0 < k + 3 →
    1 ≤ k →
    4 ≤ n →
    k ≤ n - 2 →
    Pval2 (B1mat2 n k) (Cval2 n k) =
      (k + (k + 4) / (n * (k + 3))) *
        (k + (k + 4) / (n * (k + 3)) - (k - (k + 1) / (n - 1))) -
        (k + 1) ^ 2 / (n - 1) ∧
    Pval2 (B1mat2 n k) (Cval2 n k) =
      k * ((k + 4) / (n * (k + 3))) +
        (1 / n ^ 2) * ((k + 4) / (k + 3)) ^ 2 +
        ((k + 4) / (n * (k + 3))) * ((k + 1) / (n - 1)) -
        (k + 1) / (n - 1) ∧
    Pval2 (B1mat2 n k) (Cval2 n k) =
      -3 / (n * (k + 3)) +
        (1 / n ^ 2) * ((k + 4) / (k + 3)) ^ 2 +
        (k + 1) / (n * (n - 1) * (k + 3)) ∧
    Pval2 (B1mat2 n k) (Cval2 n k) =
      (1 / (n ^ 2 * (k + 3))) *
        (-3 * n + 2 * k + 6 + 1 / (k + 3) + (k + 1) / (n - 1)) ∧
    Pval2 (B1mat2 n k) (Cval2 n k) ≤
      (1 / (n ^ 2 * (k + 3))) *
        (-3 * n + 2 * (n - 2) + 6 + 1 / 4 + 1) ∧
    Pval2 (B1mat2 n k) (Cval2 n k) < 0

end Audit.A3649s28
