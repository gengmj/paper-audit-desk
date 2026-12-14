import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3686

open scoped InnerProductSpace
open scoped BigOperators
open Finset

/-- Lemma (relaxed triangle inequality, appendix lem:norm-sum): for vectors in R^d,
    1) ||v+w||^2 <= (1+a)||v||^2 + (1+1/a)||w||^2 for any a>0, and
    2) ||sum_{i=1}^tau v_i||^2 <= tau * sum ||v_i||^2. -/
def claim_1 : Prop :=
  ∀ (d τ : ℕ), ∀ (v : Fin τ → EuclideanSpace ℝ (Fin d)),
    (∀ (a : ℝ), 0 < a → ∀ (i j : Fin τ),
      ‖v i + v j‖ ^ 2 ≤ (1 + a) * ‖v i‖ ^ 2 + (1 + 1 / a) * ‖v j‖ ^ 2) ∧
    ‖∑ i, v i‖ ^ 2 ≤ (τ : ℝ) * ∑ i, ‖v i‖ ^ 2

lemma norm_sum_one (a : ℝ) (ha : 0 < a) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) :
    ‖v + w‖ ^ 2 ≤ (1 + a) * ‖v‖ ^ 2 + (1 + 1 / a) * ‖w‖ ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  have hinv : (1 / Real.sqrt a) ^ 2 = 1 / a := by
    rw [div_pow, one_pow, hsq]
  have hcross : Real.sqrt a * (1 / Real.sqrt a) = 1 := by
    field_simp [ne_of_gt hsqrt_pos]
  have hnv : ‖Real.sqrt a • v‖ ^ 2 = a * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsqrt_pos, mul_pow, hsq]
  have hnw : ‖-(1 / Real.sqrt a) • w‖ ^ 2 = (1 / a) * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.2 hsqrt_pos), mul_pow, hinv]
  have hinner : ⟪Real.sqrt a • v, -(1 / Real.sqrt a) • w⟫_ℝ = -⟪v, w⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    calc
      Real.sqrt a * (-(1 / Real.sqrt a) * ⟪v, w⟫_ℝ)
          = -(Real.sqrt a * (1 / Real.sqrt a)) * ⟪v, w⟫_ℝ := by ring
      _ = -⟪v, w⟫_ℝ := by rw [hcross]; ring
  have hnonneg : 0 ≤ ‖Real.sqrt a • v + (-(1 / Real.sqrt a) • w)‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, hnv, hinner, hnw] at hnonneg
  rw [norm_add_sq_real]
  nlinarith [hnonneg]

lemma norm_sum_many (τ : ℕ) {E : Type*} [NormedAddCommGroup E] (v : Fin τ → E) :
    ‖∑ i, v i‖ ^ 2 ≤ (τ : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i, v i‖ ≤ ∑ i, ‖v i‖ := norm_sum_le _ _
  have hnon : 0 ≤ ‖∑ i, v i‖ := norm_nonneg _
  have hsum_non : 0 ≤ ∑ i, ‖v i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hneg_le : -(∑ i, ‖v i‖) ≤ ‖∑ i, v i‖ := by nlinarith
  have hsq_le : ‖∑ i, v i‖ ^ 2 ≤ (∑ i, ‖v i‖) ^ 2 := sq_le_sq' hneg_le h1
  have hcs : (∑ i, ‖v i‖) ^ 2 ≤ (τ : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin τ))) (f := fun i => ‖v i‖))
  exact hsq_le.trans hcs

theorem prove_claim_1 : claim_1 := by
  intro d τ v
  constructor
  · intro a ha i j
    exact norm_sum_one a ha (v i) (v j)
  · exact norm_sum_many τ v

end Audit.A3686
