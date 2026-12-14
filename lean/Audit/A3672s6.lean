import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s6

open Matrix Finset Filter Topology

def normOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, |A i j|

def trAA {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Matrix.trace (A * Aᴴ)

def claim_1 : Prop :=
  ∀ m n : ℕ, ∀ A : Matrix (Fin m) (Fin n) ℝ, ∀ α : ℝ,
    0 < m → m ≤ n →
    (∀ i j, 0 ≤ A i j) →
    (∀ i j, A i j ≤ α) → (∃ i j, A i j = α) →
    trAA A = ∑ j : Fin n, ∑ k : Fin m, |A k j| ^ 2 ∧
    (∑ j : Fin n, ∑ k : Fin m, |A k j| ^ 2) = ∑ j : Fin n, ∑ k : Fin m, (A k j) ^ 2 ∧
    (∑ j : Fin n, ∑ k : Fin m, (A k j) ^ 2) ≤
      α * (∑ j : Fin n, ∑ k : Fin m, A k j) ∧
    α * (∑ j : Fin n, ∑ k : Fin m, A k j) = α * normOne A

end Audit.A3672s6
