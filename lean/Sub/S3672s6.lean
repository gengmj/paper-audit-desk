import Mathlib
import Audit.A3672
import Audit.A3672s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3672s6

theorem solution : Audit.A3672.claim_6 ↔ Audit.A3672s6.claim_1 := by
  constructor
  · intro h m n A α hm hmn hnonneg htop htopex
    have h1 := h m n hm hmn A α hnonneg ⟨htop, htopex⟩
    have htr : Audit.A3672.trSq A = Audit.A3672s6.trAA A := rfl
    have hmass : Audit.A3672.mass A = Audit.A3672s6.normOne A := by
      unfold Audit.A3672.mass Audit.A3672s6.normOne
      exact Finset.sum_comm
    obtain ⟨h2, h3, h4, h5⟩ := h1
    refine ⟨?_, h3, h4, ?_⟩
    · rw [← htr]; exact h2
    · rw [← hmass]; exact h5
  · intro h m n hm hmn A a hnonneg htop
    have h1 := h m n A a hm hmn hnonneg htop.1 htop.2
    have htr : Audit.A3672.trSq A = Audit.A3672s6.trAA A := rfl
    have hmass : Audit.A3672.mass A = Audit.A3672s6.normOne A := by
      unfold Audit.A3672.mass Audit.A3672s6.normOne
      exact Finset.sum_comm
    obtain ⟨h2, h3, h4, h5⟩ := h1
    refine ⟨?_, h3, h4, ?_⟩
    · rw [htr]; exact h2
    · rw [hmass]; exact h5

end Sub.S3672s6
