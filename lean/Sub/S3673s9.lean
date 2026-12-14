import Mathlib
import Audit.A3673
import Audit.A3673s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3673s9

theorem solution : Audit.A3673.claim_9 ↔ Audit.A3673s9.claim_1 := by
  have h9 : ¬ Audit.A3673.claim_9 := by
    intro h
    obtain ⟨c, hc, hbound⟩ := h 1 1 100 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hrec : ∀ r : ℕ, 1 ≤ r → 0 < (fun _ : ℕ => (1 : ℝ)) r ∧ (fun _ : ℕ => (1 : ℝ)) r ≤ 1 / (1 : ℝ) ∧ (fun n : ℕ => if n % 2 = 0 then (100 : ℝ) else -99) (r - 1) * (1 - 2 * (1 : ℝ) * (fun _ : ℕ => (1 : ℝ)) r) ^ 3 + ((fun _ : ℕ => (1 : ℝ)) r * 1 / 2) * ∑ t ∈ Finset.range 3, (1 - (1 - 2 * (1 : ℝ) * (fun _ : ℕ => (1 : ℝ)) r) ^ t) ≤ (fun n : ℕ => if n % 2 = 0 then (100 : ℝ) else -99) r := by
      intro r hr
      refine ⟨by norm_num, by norm_num, ?_⟩
      have hsum : (∑ t ∈ Finset.range 3, (1 - (1 - 2 * (1 : ℝ) * (1 : ℝ)) ^ t)) = 2 := by
        norm_num [Finset.sum_range_succ]
      by_cases hpar : r % 2 = 0
      · have h2 : (r - 1) % 2 = 1 := by omega
        have h3 : (r - 1) % 2 ≠ 0 := by omega
        simp only [hsum]
        rw [if_neg h3, if_pos hpar]
        norm_num
      · have h2 : (r - 1) % 2 = 0 := by omega
        simp only [hsum]
        rw [if_pos h2, if_neg hpar]
        norm_num
    have hle := hbound (fun _ : ℕ => (1 : ℝ)) (fun n : ℕ => if n % 2 = 0 then (100 : ℝ) else -99) (by norm_num) hrec 1 1 (by norm_num) (by norm_num)
    norm_num at hle
    linarith
  have h1 : ¬ Audit.A3673s9.claim_1 := by
    intro h
    have hrec : ∀ r : ℕ, 1 ≤ r → ∀ ηseq : ℕ → ℝ, ηseq r ≤ 1 / (-1 : ℝ) → (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) r ≥ (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) (r - 1) * (1 - 2 * (-1 : ℝ) * ηseq r) ^ 1 + ηseq r * (-1) / 2 * ∑ τ ∈ Finset.range 1, (1 - (1 - 2 * (-1 : ℝ) * ηseq r) ^ τ) := by
      intro r hr ηseq hη
      have hη' : ηseq r ≤ -1 := by
        have hh := hη
        norm_num at hh
        exact hh
      by_cases hr1 : r = 1
      · subst hr1
        simp [Finset.sum_range_succ]
        linarith
      · have h2 : r - 1 ≠ 0 := by omega
        have h3 : r ≠ 0 := by omega
        simp [Finset.sum_range_succ, h2, h3]
    obtain ⟨c, hc, hb⟩ := h (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) (-1) (-1) 1 1 hrec
    have hle := hb (fun _ : ℕ => (-1 : ℝ)) 1 (by norm_num) (by norm_num) (hrec 1 (by norm_num) (fun _ : ℕ => (-1 : ℝ)) (by norm_num))
    norm_num at hle
    linarith
  exact iff_of_false h9 h1

end Sub.S3673s9
