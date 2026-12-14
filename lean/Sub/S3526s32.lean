import Mathlib
import Audit.A3526
import Audit.A3526s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s32

theorem solution : Audit.A3526.claim_32 ↔ Audit.A3526s32.claim_1 := by
  have hc : Audit.A3526s32.cval2 = 1666 / 1000 := by
    norm_num [Audit.A3526s32.cval2]
  have h028 : (0.028 : ℝ) = 28 / 1000 := by norm_num
  have h004 : (0.004 : ℝ) = 4 / 1000 := by norm_num
  have h10 : (1 : ℝ) / 10 ^ 6 = 1 / 1000000 := by norm_num
  have hphi : ∀ k i : ℕ,
      Audit.A3526.phiApp k i (1666 / 1000) = Audit.A3526s32.phi2 k i := by
    intro k i
    unfold Audit.A3526.phiApp Audit.A3526s32.phi2
    rw [hc]
    ring
  have hrho : ∀ i : ℕ, 1 ≤ i →
      (if i ≤ 2 then (0 : ℝ) else if i = 3 then 1 / 8 else 1) =
        Audit.A3526s32.rho2 i := by
    intro i hi
    by_cases h3 : i = 3
    · subst h3
      norm_num [Audit.A3526s32.rho2]
    by_cases h2 : i ≤ 2
    · have hi12 : i = 1 ∨ i = 2 := by omega
      rcases hi12 with rfl | rfl <;> norm_num [Audit.A3526s32.rho2]
    · have h1 : i ≠ 1 := by omega
      have h2' : i ≠ 2 := by omega
      simp [h2, h3, h1, h2', Audit.A3526s32.rho2]
  have hsumNum : ∀ k : ℕ,
      (∑ i ∈ Finset.Icc 1 (k - 1),
        (fun j => if j ≤ 2 then (0 : ℝ) else if j = 3 then 1 / 8 else 1) i *
          Audit.A3526.phiApp k i (1666 / 1000)) =
        Audit.A3526s32.sumNum2 k := by
    intro k
    unfold Audit.A3526s32.sumNum2
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [hrho i hi.1, hphi k i]
  have hsumDen : ∀ k : ℕ,
      (∑ i ∈ Finset.Icc 1 (k - 1),
        (((i : ℝ) + 1) / (i : ℝ)) *
          (fun j => if j ≤ 2 then (0 : ℝ) else if j = 3 then 1 / 8 else 1) i *
          Audit.A3526.phiApp k i (1666 / 1000)) =
        Audit.A3526s32.sumDen2 k := by
    intro k
    unfold Audit.A3526s32.sumDen2
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [hrho i hi.1, hphi k i]
  have hq2 : ∀ k : ℕ,
      Audit.A3526.q2Ratio (1666 / 1000) k
          (fun j => if j ≤ 2 then (0 : ℝ) else if j = 3 then 1 / 8 else 1) =
        Audit.A3526s32.ratio2 k := by
    intro k
    unfold Audit.A3526.q2Ratio Audit.A3526s32.ratio2
    rw [hsumNum k, hsumDen k]
  have hlarge1 : ∀ (k : ℕ) (s : ℝ),
      Audit.A3526s32.largestOne2 k s =
        s * Audit.A3526.q1Ratio (1666 / 1000) k := by
    intro k s
    unfold Audit.A3526s32.largestOne2 Audit.A3526.q1Ratio
    rw [hc]
    ring
  have hlarge2 : ∀ (k : ℕ) (s : ℝ),
      Audit.A3526s32.largestTwo2 k s =
        s * Audit.A3526.q2Ratio (1666 / 1000) k
          (fun j => if j ≤ 2 then (0 : ℝ) else if j = 3 then 1 / 8 else 1) := by
    intro k s
    unfold Audit.A3526s32.largestTwo2
    rw [hq2 k]
  constructor
  · intro h k hk1 hk2
    obtain ⟨h1, h2⟩ := h k hk1 hk2
    constructor
    · intro s hs
      have hcons : (28 / 1000 : ℝ) ≤
          Audit.A3526.q1Ratio (1666 / 1000) k -
            Audit.A3526.q2Ratio (1666 / 1000) k
              (fun j => if j ≤ 2 then (0 : ℝ) else if j = 3 then 1 / 8 else 1) := h1
      rw [hlarge1 k s, hlarge2 k s, h028]
      have hle : Audit.A3526.q2Ratio (1666 / 1000) k
              (fun j => if j ≤ 2 then (0 : ℝ) else if j = 3 then 1 / 8 else 1) +
            28 / 1000 ≤ Audit.A3526.q1Ratio (1666 / 1000) k := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle hs.le
      have hexp : s * (Audit.A3526.q2Ratio (1666 / 1000) k
              (fun j => if j ≤ 2 then (0 : ℝ) else if j = 3 then 1 / 8 else 1) +
            28 / 1000) =
          s * Audit.A3526.q2Ratio (1666 / 1000) k
              (fun j => if j ≤ 2 then (0 : ℝ) else if j = 3 then 1 / 8 else 1) +
            28 / 1000 * s := by ring
      rw [hexp] at hmul
      linarith
    · rw [hc, h004]
      rw [hsumNum k] at h2
      rw [h10] at h2
      linarith
  · intro h k hk1 hk2
    obtain ⟨h1, h2⟩ := h k hk1 hk2
    refine ⟨?_, ?_⟩
    · show (28 / 1000 : ℝ) ≤
        Audit.A3526.q1Ratio (1666 / 1000) k -
          Audit.A3526.q2Ratio (1666 / 1000) k
            (fun j => if j ≤ 2 then (0 : ℝ) else if j = 3 then 1 / 8 else 1)
      have hspec := h1 1 (by norm_num)
      rw [hlarge1 k 1, hlarge2 k 1, h028] at hspec
      simp only [one_mul] at hspec
      linarith
    · show (∑ i ∈ Finset.Icc 1 (k - 1),
          (fun j => if j ≤ 2 then (0 : ℝ) else if j = 3 then 1 / 8 else 1) i *
            Audit.A3526.phiApp k i (1666 / 1000)) + (4 / 1000 : ℝ) ≤
        ((1666 / 1000 : ℝ) - 1) / (1666 / 1000) ^ 2 - (1 : ℝ) / 10 ^ 6
      rw [hsumNum k, h10]
      rw [hc, h004] at h2
      linarith

end Sub.S3526s32
