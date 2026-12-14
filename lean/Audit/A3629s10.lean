import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s10

def AdjRel {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  M i j ≠ 0
def Irred {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (AdjRel M) i j
def LoopLessLap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.IsSymm ∧ Irred M ∧ (∀ i j, i ≠ j → M i j ≤ 0) ∧ (∀ i, ∑ j, M i j = 0)
def IsPinverse {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M * D * M = M ∧ D * M * D = D ∧ (M * D).transpose = M * D ∧ (D * M).transpose = D * M
def eVec {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun k => if k = i then 1 else 0
def diffVec {n : ℕ} (i j : Fin n) : Fin n → ℝ :=
  fun a => eVec i a - eVec j a
def bilin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, x a * (M a b * y b)
def quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  bilin M (diffVec i j) (diffVec i j)
def onesMat {n : ℕ} : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ => 1
def claim_1 : Prop :=
  ∀ (n : ℕ) (L Ld R : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ),
    LoopLessLap L → IsPinverse L Ld →
    (∀ i j, R i j = quad Ld i j) → δ ≠ 0 →
    (L + (δ / n) • onesMat)⁻¹ = Ld + (1 / (δ * n)) • onesMat ∧
    (∀ i j, R i j = quad Ld i j ∧
      R i j = quad (L + (δ / n) • onesMat)⁻¹ i j) ∧
    (3 ≤ n → ∀ i j : Fin (n - 1),
      R (Fin.castLE (Nat.sub_le n 1) i) (Fin.castLE (Nat.sub_le n 1) j) =
        quad Ld (Fin.castLE (Nat.sub_le n 1) i) (Fin.castLE (Nat.sub_le n 1) j) ∧
      R (Fin.castLE (Nat.sub_le n 1) i) (Fin.castLE (Nat.sub_le n 1) j) =
        quad (L.submatrix (Fin.castLE (Nat.sub_le n 1)) (Fin.castLE (Nat.sub_le n 1)))⁻¹ i j)

end Audit.A3629s10
