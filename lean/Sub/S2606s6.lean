import Mathlib
import Audit.A2606
import Audit.A2606s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2606s6

theorem solution : Audit.A2606.claim_6 ↔ Audit.A2606s6.claim_1 := by
  constructor
  · intro h n k t W ht hW
    obtain ⟨hternW, hprodW⟩ := hW
    have htern : ∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1 := by
      intro i j
      rcases hternW i j with hh | hh | hh
      · exact Or.inr (Or.inr hh)
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
    have hWA : Audit.A2606.weighIs (Fin n) k W := ⟨htern, hprodW⟩
    obtain ⟨hternP, hprodP⟩ := h n k W hWA
    have hmat : Audit.A2606s6.WPrime W = Audit.A2606.primeMat W := by
      ext p q
      simp [Audit.A2606.primeMat, Audit.A2606s6.WPrime, Audit.A2606s6.colVec]
    have htern2 : Audit.A2606s6.IsTernaryMatrix (Audit.A2606s6.WPrime W) := by
      intro a b
      rw [hmat]
      rcases hternP a b with hh | hh | hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr hh)
      · exact Or.inl hh
    have hprod2 : Audit.A2606s6.WPrime W * Matrix.transpose (Audit.A2606s6.WPrime W) = (k : ℤ) • 1 := by
      rw [hmat]
      exact hprodP
    exact ⟨htern2, htern2, hprod2⟩
  · intro h n k W hW
    obtain ⟨hternW, hprodW⟩ := hW
    have htern : Audit.A2606s6.IsTernaryMatrix W := by
      intro i j
      rcases hternW i j with hh | hh | hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr hh)
      · exact Or.inl hh
    have hWB : Audit.A2606s6.IsWeighingMatrix W (k : ℤ) := ⟨htern, hprodW⟩
    obtain ⟨hternP, hweighP⟩ := h n k n W rfl hWB
    obtain ⟨-, hprodP⟩ := hweighP
    have hmat : Audit.A2606s6.WPrime W = Audit.A2606.primeMat W := by
      ext p q
      simp [Audit.A2606.primeMat, Audit.A2606s6.WPrime, Audit.A2606s6.colVec]
    have htern2 : ∀ a b, Audit.A2606.primeMat W a b = -1 ∨ Audit.A2606.primeMat W a b = 0 ∨ Audit.A2606.primeMat W a b = 1 := by
      intro a b
      rw [← hmat]
      rcases hternP a b with hh | hh | hh
      · exact Or.inr (Or.inr hh)
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
    have hprod2 : Audit.A2606.primeMat W * Matrix.transpose (Audit.A2606.primeMat W) = (k : ℤ) • 1 := by
      rw [← hmat]
      exact hprodP
    exact ⟨htern2, hprod2⟩

end Sub.S2606s6
