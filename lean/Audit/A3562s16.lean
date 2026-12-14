import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s16

open scoped BigOperators
def isGAP {G : Type} [AddCommGroup G] (r : ℕ) (P : Finset G) : Prop :=
  ∃ (a : G) (v : Fin r → G) (M : Fin r → ℤ),
    (∀ i, 0 ≤ M i) ∧
    (P : Set G) = { x | ∃ m : Fin r → ℤ,
      (∀ i, -(M i : ℝ) / 2 < (m i : ℝ) ∧ (m i : ℝ) < (M i : ℝ) / 2) ∧
      x = a + ∑ i, (m i) • v i }
def isProperGAP {G : Type} [AddCommGroup G] (r : ℕ) (P : Finset G) : Prop :=
  ∃ (a : G) (v : Fin r → G) (M : Fin r → ℤ),
    (∀ i, 0 ≤ M i) ∧
    (P : Set G) = { x | ∃ m : Fin r → ℤ,
      (∀ i, -(M i : ℝ) / 2 < (m i : ℝ) ∧ (m i : ℝ) < (M i : ℝ) / 2) ∧
      x = a + ∑ i, (m i) • v i } ∧
    (∀ m m' : Fin r → ℤ,
      (∀ i, -(M i : ℝ) / 2 < (m i : ℝ) ∧ (m i : ℝ) < (M i : ℝ) / 2) →
      (∀ i, -(M i : ℝ) / 2 < (m' i : ℝ) ∧ (m' i : ℝ) < (M i : ℝ) / 2) →
      (∑ i, (m i) • v i) = (∑ i, (m' i) • v i) → m = m')
def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℕ) (G : Type) [AddCommGroup G] (P : Finset G),
      isGAP r P →
      (∀ x : G, x ≠ 0 →
        (r : ℝ) ^ (C * (r : ℝ) ^ 3) * (P.card : ℝ) ≤ (addOrderOf x : ℝ)) →
      ∃ (Q : Finset G) (r' : ℕ),
        r' ≤ r ∧ isProperGAP r' Q ∧ P ⊆ Q ∧
        (Q.card : ℝ) ≤ (r : ℝ) ^ (C * (r : ℝ) ^ 3) * (P.card : ℝ)

end Audit.A3562s16
