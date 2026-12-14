import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s13

open scoped Matrix
def OnesM {n : ℕ} : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1
def augMat {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks T (-s • Matrix.of fun _ _ => (1 : ℝ))
    (-s • Matrix.of fun _ _ => (1 : ℝ)) (Matrix.of fun _ _ => (n : ℝ) * s)
def claim_1 : Prop :=
  ∀ (n : ℕ) (a b : ℝ)
    (P : ∀ m : ℕ, Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ)
    (Ph : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ → Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ),
    0 < a → 0 ≤ b →
    let Q : Matrix (Fin n) (Fin n) ℝ := a • ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - OnesM) + b • 1
    (b = 0 → P n Q = (1 / (n ^ 2 * a ^ 2)) • Q ∧
       P n Q = (1 / (n ^ 2 * a)) • ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - OnesM)) ∧
    (0 < b → Q⁻¹ = (-(a / (b * (a * n + b)))) • ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - OnesM) +
       (b⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    (0 < b →
      let d : ℝ := 1 / (b * (n + 1) ^ 2)
      let c : ℝ := -d * (a - (n + 2) * b) / (a * n + b)
      Ph (augMat Q b) = augMat (c • ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - OnesM) + d • 1) d)

end Audit.A3629s13
