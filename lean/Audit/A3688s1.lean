import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3688s1

def IsTrimmedVersion (n : ℕ) (S S' : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, S' i j ≠ 0 → S i j ≠ 0) ∧
  (∀ i j, S' i j ≠ 0 → S' i j = S i j)

def IsUniqueSolution (n : ℕ)
    (obj : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (L₀ S₀ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L₀ + S₀ = M ∧
  (∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = M → obj (L₀, S₀) ≤ obj (L, S)) ∧
  (∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = M → obj (L, S) ≤ obj (L₀, S₀) → L = L₀ ∧ S = S₀)

def claim_1 : Prop :=
  ∀ n : ℕ,
  ∀ (obj : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) → ℝ),
  ∀ L₀ S₀ S₀' : Matrix (Fin n) (Fin n) ℝ,
    IsTrimmedVersion n S₀ S₀' →
    IsUniqueSolution n obj (L₀ + S₀) L₀ S₀ →
    IsUniqueSolution n obj (L₀ + S₀') L₀ S₀'

end Audit.A3688s1
