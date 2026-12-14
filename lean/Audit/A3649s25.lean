import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s25

def is_subregular (n : ℕ) (Δ δ : ℕ) (degree_list : Fin n → ℕ) : Prop :=
  (Δ - δ = 1) ∧
  (∃ v : Fin n, (∀ u : Fin n, u ≠ v → degree_list u = δ) ∧ degree_list v = Δ) ∨
  (∃ v : Fin n, (∀ u : Fin n, u ≠ v → degree_list u = Δ) ∧ degree_list v = δ)

def claim_1 : Prop :=
  ∀ (n : ℕ) (m : ℕ) (Δ δ : ℕ) (degree_list : Fin n → ℕ),
  n ≥ 4 →
  is_subregular n Δ δ degree_list →
  δ ≥ 1 ∧ (m : ℝ) > (n : ℝ) / 2

end Audit.A3649s25
