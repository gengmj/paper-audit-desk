import Mathlib
import Audit.A3600
import Audit.A3600s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3600s2

theorem solution : Audit.A3600.claim_2 ↔ Audit.A3600s2.claim_1 := by
  constructor
  · intro h n v ξ ξ' h0 h1 h2 h3
    by_cases hc : ξ + ξ' ≥ 1
    · unfold Audit.A3600s2.F Audit.A3600s2.G
      rw [if_pos hc]
      have hprod : (∏ j : Fin n, ((15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * Real.pi * (ξ + ξ' - 1) * (v j : ℝ)))) = ∏ j : Fin n, ((15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * Real.pi * (ξ + ξ') * (v j : ℝ))) := by
        apply Finset.prod_congr rfl
        intro j _
        have heq : 2 * Real.pi * (ξ + ξ') * (v j : ℝ) = 2 * Real.pi * (ξ + ξ' - 1) * (v j : ℝ) + (v j : ℤ) * (2 * Real.pi) := by
          push_cast
          ring
        rw [heq, Real.cos_add_int_mul_two_pi]
      rw [hprod]
      exact h n v ξ ξ' ⟨h0, h1⟩ ⟨h2, h3⟩
    · unfold Audit.A3600s2.F Audit.A3600s2.G
      rw [if_neg hc]
      exact h n v ξ ξ' ⟨h0, h1⟩ ⟨h2, h3⟩
  · intro h n v ξ ξ' hξ hξ'
    have hs := h n v ξ ξ' hξ.1 hξ.2 hξ'.1 hξ'.2
    by_cases hc : ξ + ξ' ≥ 1
    · unfold Audit.A3600s2.F Audit.A3600s2.G at hs
      rw [if_pos hc] at hs
      have hprod : (∏ j : Fin n, ((15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * Real.pi * (ξ + ξ' - 1) * (v j : ℝ)))) = ∏ j : Fin n, ((15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * Real.pi * (ξ + ξ') * (v j : ℝ))) := by
        apply Finset.prod_congr rfl
        intro j _
        have heq : 2 * Real.pi * (ξ + ξ') * (v j : ℝ) = 2 * Real.pi * (ξ + ξ' - 1) * (v j : ℝ) + (v j : ℤ) * (2 * Real.pi) := by
          push_cast
          ring
        rw [heq, Real.cos_add_int_mul_two_pi]
      rw [hprod] at hs
      exact hs
    · unfold Audit.A3600s2.F Audit.A3600s2.G at hs
      rw [if_neg hc] at hs
      exact hs

end Sub.S3600s2
