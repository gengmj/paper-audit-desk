import Mathlib
import Audit.A3591
import Audit.A3591s53

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3591s53

theorem solution : Audit.A3591.claim_53 ↔ Audit.A3591s53.claim_1 := by
  have h1 : ¬ Audit.A3591.claim_53 := by
    intro h
    have hg : ∀ i : Unit, Audit.A3591.rdGraph ((fun _ : Unit => (0 : Matrix (Fin 2) (Fin 2) ℝ)) i) := by
      intro i
      refine ⟨?_, ?_, ?_⟩
      · intro x
        simp
      · intro x y
        simp
      · intro x y hx
        simp at hx
    have hspec := h Unit (fun _ => Fin 2) (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ)) hg (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
    have he := (hspec.1 (Audit.A3591.rdDiff (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)))).mpr rfl
    have h0 := he ⟨⟩
    simp [Audit.A3591.rdDiff] at h0
  have h2 : ¬ Audit.A3591s53.claim_1 := by
    intro h
    have hspec := h 1 (fun _ _ _ => False) (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun j _ => Or.inl rfl) (fun j _ hj => hj)
    obtain ⟨β, hβ, _huniq⟩ := hspec.2
    obtain ⟨hbin, hadj⟩ := hβ
    have h0 := hadj 0
    have hb := hbin 0 (by norm_num)
    rcases hb with hb | hb
    · have h01 := h0.1 hb
      simp at h01
    · have hf := h0.2 hb
      exact False.elim hf
  constructor
  · intro ha
    exact absurd ha h1
  · intro hb
    exact absurd hb h2

end Sub.S3591s53
