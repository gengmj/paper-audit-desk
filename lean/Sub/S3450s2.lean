import Mathlib
import Audit.A3450
import Audit.A3450s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s2

open scoped Pointwise

theorem solution : Audit.A3450.claim_2 ↔ Audit.A3450s2.claim_1 := by
  have key : ∀ (Y : Type) [Fintype Y] (f g : Y → ℝ),
      Audit.A3450.innerProd f g = Audit.A3450s2.inn f g := by
    intro Y _ f g
    unfold Audit.A3450.innerProd Audit.A3450s2.inn
    rw [div_eq_mul_inv, mul_comm]
  constructor
  · intro h Y _ K L hKc hLc hKv hLv h0K h0L f hf
    have hnf : f ∉ K + L := by
      intro hmem
      rw [Set.mem_add] at hmem
      obtain ⟨g, hg, h', hh, rfl⟩ := hmem
      exact hf g hg h' hh rfl
    obtain ⟨φ, h1, h2, h3⟩ := h Y K L f hKc hKv h0K hLc hLv h0L hnf
    refine ⟨φ, ?_, ?_, ?_⟩
    · rw [← key]; exact h1
    · intro g hg; rw [← key]; exact h2 g hg
    · intro g hg; rw [← key]; exact h3 g hg
  · intro h Y _ K L f hKc hKv h0K hLc hLv h0L hnf
    have hf : ∀ g ∈ K, ∀ h' ∈ L, g + h' ≠ f := by
      intro g hg h' hh heq
      apply hnf
      rw [Set.mem_add]
      exact ⟨g, hg, h', hh, heq⟩
    obtain ⟨φ, h1, h2, h3⟩ := h K L hKc hLc hKv hLv h0K h0L f hf
    refine ⟨φ, ?_, ?_, ?_⟩
    · rw [key]; exact h1
    · intro g hg; rw [key]; exact h2 g hg
    · intro g hg; rw [key]; exact h3 g hg

end Sub.S3450s2
