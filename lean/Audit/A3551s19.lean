import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s19

open Finset
def deg_one {n : ℕ} (A : Finset (Finset (Fin n))) (x : Fin n) : ℕ :=
  (A.filter fun e => x ∈ e).card
def deg_two {n : ℕ} (A : Finset (Finset (Fin n))) (x y : Fin n) : ℕ :=
  (A.filter fun e => x ∈ e ∧ y ∈ e).card
def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧
    ∀ D n : ℕ, ∀ A : Finset (Finset (Fin n)),
      (∀ e ∈ A, e.card = k) →
      (∀ x : Fin n, (1 - b) * (D : ℝ) ≤ (deg_one A x : ℝ) ∧
        (deg_one A x : ℝ) ≤ (1 + b) * (D : ℝ)) →
      (∀ x y : Fin n, (deg_two A x y : ℝ) < b * (D : ℝ)) →
      ∃ M : Finset (Finset (Fin n)), M ⊆ A ∧
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
        (n : ℝ) - ((M.biUnion id).card : ℝ) ≤ a * (n : ℝ)

end Audit.A3551s19
