import Mathlib
import Audit.A3633
import Audit.A3633s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3633s26

theorem solution : Audit.A3633.claim_26 ↔ Audit.A3633s26.claim_1 := by
  have h2 : ¬ Audit.A3633.claim_26 := by
    intro h
    have hprob : Audit.A3633.IsProb (fun _ : Unit => (1 : ℝ)) :=
      ⟨fun _ => zero_le_one, by simp⟩
    have hpos : Audit.A3633.PosSupport (fun _ : Unit => (1 : ℝ)) :=
      fun _ => zero_lt_one
    have hsub : Audit.A3633.DsubGd (fun _ : Unit => (1 : ℝ))
        (fun _ : Unit => (1 : ℝ)) 0 (1 / 4 : ℝ) := by
      constructor
      · simp [Audit.A3633.KLd]
      · intro lam
        have hle : (1 : ℝ) ≤ Real.exp (lam ^ 2 * (1 / 4 : ℝ) ^ 2 / 2) := by
          have h1 := Real.add_one_le_exp (lam ^ 2 * (1 / 4 : ℝ) ^ 2 / 2)
          have h2 := sq_nonneg lam
          nlinarith
        calc ∑ a : Unit, (1 : ℝ) * Real.exp
                (lam * (Real.log ((1 : ℝ) / 1)
                  - Audit.A3633.KLd (fun _ : Unit => (1 : ℝ))
                    (fun _ : Unit => (1 : ℝ))))
            = 1 := by simp [Audit.A3633.KLd]
          _ ≤ Real.exp (lam ^ 2 * (1 / 4 : ℝ) ^ 2 / 2) := hle
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hlam : |(1 / 8 : ℝ)| < 1 / (8 * Real.sqrt (1 / 4 : ℝ)) := by
      rw [hsqrt, abs_of_pos (by norm_num)]
      norm_num
    obtain ⟨hA, hB⟩ := h (α := Unit)
      (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      0 (1 / 4 : ℝ) 0 (1 / 4 : ℝ) (1 / 4 : ℝ) (1 / 8 : ℝ)
      hprob hprob hprob hpos hpos hpos
      (by norm_num) (by norm_num) (le_refl _) (le_refl _)
      (by norm_num) (le_refl _) (by positivity) (by positivity)
      hlam hsub hsub hsub hsub
    have hc : (0 : ℝ) < (1 / 4 : ℝ) ^ ((5 : ℝ) / 2) := by positivity
    have hl : (0 : ℝ) < (1 / 8 : ℝ) ^ 2 := by positivity
    nlinarith [mul_pos hc hl]
  have h1 : ¬ Audit.A3633s26.claim_1 := by
    intro h
    obtain ⟨hA, hB⟩ := h 1 0 0 0 (fun k => if k = 3 then (6 : ℝ) else 0)
      (le_refl _) (le_refl _) (le_refl _) (le_refl _) (by norm_num)
    have hzero : ∀ b : ℕ, b ≠ 3 →
        (if 3 ≤ b then (1 : ℝ) ^ b / (Nat.factorial b : ℝ)
          * (if b = 3 then (6 : ℝ) else 0) else 0) = 0 := by
      intro b hb
      by_cases h3 : 3 ≤ b
      · rw [if_pos h3, if_neg hb, mul_zero]
      · rw [if_neg h3]
    have htsum : (∑' k : ℕ, if 3 ≤ k then (1 : ℝ) ^ k / (Nat.factorial k : ℝ)
        * (if k = 3 then (6 : ℝ) else 0) else 0) = 1 := by
      rw [tsum_eq_single 3 hzero]
      norm_num [Nat.factorial]
    have hrpow : (0 : ℝ) ^ ((5 : ℝ) / 2) = 0 := Real.zero_rpow (by norm_num)
    rw [htsum, hrpow] at hA
    norm_num at hA
  exact iff_of_false h2 h1

end Sub.S3633s26
