import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3657

open scoped BigOperators

/- Lemma 6 (sumlemma)：若两组实数之和相同，则 Σ(u_i-z)² - Σ(w_i-z)² 与 z 无关。 -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (u w : Fin n → ℝ),
    (∑ i, u i) = (∑ i, w i) →
    ∀ z₁ z₂ : ℝ,
      (∑ i, (u i - z₁)^2) - (∑ i, (w i - z₁)^2) =
      (∑ i, (u i - z₂)^2) - (∑ i, (w i - z₂)^2)

theorem prove_claim_1 : claim_1 := by
  intro n u w hsum z₁ z₂
  have hf : ∀ z : ℝ,
      (∑ i, (u i - z)^2) - (∑ i, (w i - z)^2) =
      (∑ i, (u i)^2) - (∑ i, (w i)^2) := by
    intro z
    have hz : (∑ i, u i) = (∑ i, w i) := hsum
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp [Finset.sum_const]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hz]
    ring
  rw [hf z₁, hf z₂]

end Audit.A3657
