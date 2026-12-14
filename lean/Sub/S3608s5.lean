import Mathlib
import Audit.A3608
import Audit.A3608s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3608s5

theorem solution : Audit.A3608.claim_5 ↔ Audit.A3608s5.claim_1 := by
  have hc_all : ∀ m : ℕ, (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hch : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
      rw [hch]
      simp only [Nat.choose_one_right, Nat.cast_add, ih]
      push_cast
      ring
  have hA : Audit.A3608.claim_5 := by
    unfold Audit.A3608.claim_5
    intro n s q hn hq hs
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqR : q ≠ 0 := by linarith
    have hp : Audit.A3608.pOf n s q = 0 := by
      unfold Audit.A3608.pOf
      rw [hs]
      simp
    have hmem : 2 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨le_refl 2, hn⟩
    have hzero : ∀ b ∈ Finset.Icc 2 n, b ≠ 2 →
        (n.choose b : ℝ) * (q / (n : ℝ)) * (((b : ℝ) - 1) / (n : ℝ)) *
          (0 : ℝ) ^ (b - 2) * (1 - (0 : ℝ)) ^ (n - (b - 1)) = 0 := by
      intro b hb hb2
      have hb_ge : 2 ≤ b := (Finset.mem_Icc.mp hb).1
      have hexp : b - 2 ≠ 0 := by omega
      simp [zero_pow hexp]
    unfold Audit.A3608.codedRate Audit.A3608.uncodedRate
    rw [hp, hs, Finset.sum_eq_single_of_mem 2 hmem hzero, hc_all n,
      show (2 : ℕ) - 2 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl]
    simp only [Nat.cast_ofNat, pow_zero, mul_one, sub_zero, one_pow]
    field_simp
    ring
  have hB : Audit.A3608s5.claim_1 := by
    unfold Audit.A3608s5.claim_1
    intro q n hq hn s hs
    have hnR : n ≠ 0 := ne_of_gt hn
    have hqR : q ≠ 0 := ne_of_gt hq
    unfold Audit.A3608s5.codedShufflingRateLimit Audit.A3608s5.uncodedShufflingRate
    rw [hs]
    field_simp
    ring
  exact ⟨fun _ => hB, fun _ => hA⟩

end Sub.S3608s5
