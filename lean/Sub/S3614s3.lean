import Mathlib
import Audit.A3614
import Audit.A3614s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3614s3

theorem solution : Audit.A3614.claim_3 ↔ Audit.A3614s3.claim_1 := by
  constructor
  · intro h n hex
    obtain ⟨x1, x2, x3, x4, hm1, hm2, hm3, hm4, heq⟩ := hex
    have hc1 : Int.ModEq 20 x1 12 := by
      show x1 % 20 = (12 : ℤ) % 20
      simp [hm1]
    have hc2 : Int.ModEq 20 x2 12 := by
      show x2 % 20 = (12 : ℤ) % 20
      simp [hm2]
    have hc3 : Int.ModEq 20 x3 12 := by
      show x3 % 20 = (12 : ℤ) % 20
      simp [hm3]
    have hc4 : Int.ModEq 20 x4 12 := by
      show x4 % 20 = (12 : ℤ) % 20
      simp [hm4]
    obtain ⟨y1, y2, y3, y4, hyeq, hy1, hy2, hy3, hy4⟩ := h n x1 x2 x3 x4 heq hc1 hc2 hc3 hc4
    have hmy1 : y1 % 20 = 12 := by
      have ht : y1 % 20 = (12 : ℤ) % 20 := hy1
      simpa using ht
    have hmy2 : y2 % 20 = 12 := by
      have ht : y2 % 20 = (12 : ℤ) % 20 := hy2
      simpa using ht
    have hmy3 : y3 % 20 = 12 := by
      have ht : y3 % 20 = (12 : ℤ) % 20 := hy3
      simpa using ht
    have hmy4 : y4 % 20 = 12 := by
      have ht : y4 % 20 = (12 : ℤ) % 20 := hy4
      simpa using ht
    refine ⟨y1, y2, y3, y4, hmy1, hmy2, hmy3, hmy4, ?_⟩
    push_cast at hyeq ⊢
    exact hyeq
  · intro h n x1 x2 x3 x4 heq hc1 hc2 hc3 hc4
    have hm1 : x1 % 20 = 12 := by
      have ht : x1 % 20 = (12 : ℤ) % 20 := hc1
      simpa using ht
    have hm2 : x2 % 20 = 12 := by
      have ht : x2 % 20 = (12 : ℤ) % 20 := hc2
      simpa using ht
    have hm3 : x3 % 20 = 12 := by
      have ht : x3 % 20 = (12 : ℤ) % 20 := hc3
      simpa using ht
    have hm4 : x4 % 20 = 12 := by
      have ht : x4 % 20 = (12 : ℤ) % 20 := hc4
      simpa using ht
    obtain ⟨y1, y2, y3, y4, hmy1, hmy2, hmy3, hmy4, hyeq⟩ := h n ⟨x1, x2, x3, x4, hm1, hm2, hm3, hm4, heq⟩
    have hy1 : Int.ModEq 20 y1 12 := by
      show y1 % 20 = (12 : ℤ) % 20
      simp [hmy1]
    have hy2 : Int.ModEq 20 y2 12 := by
      show y2 % 20 = (12 : ℤ) % 20
      simp [hmy2]
    have hy3 : Int.ModEq 20 y3 12 := by
      show y3 % 20 = (12 : ℤ) % 20
      simp [hmy3]
    have hy4 : Int.ModEq 20 y4 12 := by
      show y4 % 20 = (12 : ℤ) % 20
      simp [hmy4]
    refine ⟨y1, y2, y3, y4, ?_, hy1, hy2, hy3, hy4⟩
    push_cast at hyeq ⊢
    exact hyeq

end Sub.S3614s3
