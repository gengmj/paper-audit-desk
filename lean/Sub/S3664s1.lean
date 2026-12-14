import Mathlib
import Audit.A3664
import Audit.A3664s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3664s1

theorem solution : Audit.A3664.claim_1 ↔ Audit.A3664s1.claim_1 := by
  constructor
  · intro h n hx
    obtain ⟨x1, x2, x3, x4, h1, h2, h3, h4, heq⟩ := hx
    obtain ⟨y1, y2, y3, y4, hyeq, hy1, hy2, hy3, hy4⟩ :=
      h n x1 x2 x3 x4 heq (by exact h1) (by exact h2) (by exact h3) (by exact h4)
    exact ⟨y1, y2, y3, y4, by exact hy1, by exact hy2, by exact hy3, by exact hy4, hyeq⟩
  · intro h n x1 x2 x3 x4 heq hx1 hx2 hx3 hx4
    obtain ⟨y1, y2, y3, y4, hy1, hy2, hy3, hy4, hyeq⟩ :=
      h n ⟨x1, x2, x3, x4, by exact hx1, by exact hx2, by exact hx3, by exact hx4, heq⟩
    exact ⟨y1, y2, y3, y4, hyeq, by exact hy1, by exact hy2, by exact hy3, by exact hy4⟩

end Sub.S3664s1
