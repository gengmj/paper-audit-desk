import Mathlib
import Audit.A3081
import Audit.A3081s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3081s12

theorem solution : Audit.A3081.claim_12 ↔ Audit.A3081s12.claim_1 := by
  have hceq1 : Audit.A3081.specialC 2 = ({2, 3} : Finset ℕ) := by
    ext x
    simp [Audit.A3081.specialC]
    omega
  have hceq2 : Audit.A3081s12.cSet 2 = ({2, 3} : Finset ℕ) := by
    ext x
    simp [Audit.A3081s12.cSet]
    omega
  have h1 : ¬ Audit.A3081.claim_12 := by
    intro h
    have key : ∀ i ∈ Finset.Icc 1 7, ∀ j ∈ Finset.Icc 1 7, j < i →
        Audit.A3081.moveF i j ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset ℕ)) =
          ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset ℕ)) := by decide
    have hu : Audit.A3081.uniformFam 7 2 ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset ℕ)) := by
      unfold Audit.A3081.uniformFam Audit.A3081.layer Audit.A3081.initialN
      decide
    have hs : Audit.A3081.shiftedF 7 ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset ℕ)) := by
      unfold Audit.A3081.shiftedF Audit.A3081.shiftedFrom
      intro i j hj hji hi
      exact key i (Finset.mem_Icc.mpr ⟨by omega, hi⟩) j (Finset.mem_Icc.mpr ⟨hj, by omega⟩) hji
    have hm : Audit.A3081.meetsFam ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset ℕ)) := by
      unfold Audit.A3081.meetsFam
      decide
    have hnc : ¬ Audit.A3081.hasCenter 7 ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset ℕ)) := by
      unfold Audit.A3081.hasCenter Audit.A3081.initialN
      decide
    have hres := h 7 2 (by norm_num) (by norm_num)
      ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset ℕ)) hu hs hm hnc
    have hc : ({2, 3} : Finset ℕ) ∈ ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset ℕ)) := by simp
    have hmem := hres.2 (Finset.mem_image_of_mem (Audit.A3081.hmMap 2) hc)
    have hmap : Audit.A3081.hmMap 2 ({2, 3} : Finset ℕ) = ({2, 3} : Finset ℕ) := by
      unfold Audit.A3081.hmMap
      rw [if_pos hceq1.symm]
    unfold Audit.A3081.fullStar at hmem
    simp only [Finset.mem_filter] at hmem
    rw [hmap] at hmem
    simp at hmem
  have h2 : ¬ Audit.A3081s12.claim_1 := by
    intro h
    have hsub : ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset ℕ)) ⊆ Audit.A3081s12.binomFam 7 2 := by
      unfold Audit.A3081s12.binomFam Audit.A3081s12.intervalNs
      decide
    have hint : Audit.A3081s12.intersectingFam ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset ℕ)) := by
      unfold Audit.A3081s12.intersectingFam
      decide
    have hsh : Audit.A3081s12.shiftedFam 7 ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset ℕ)) := by
      unfold Audit.A3081s12.shiftedFam Audit.A3081s12.intervalNs
      decide
    have hc : Audit.A3081s12.cSet 2 ∈ ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset ℕ)) := by
      rw [hceq2]
      simp
    obtain ⟨phi, phiPrime, hstar, hinj, hfix, hphi, hone, htwo⟩ :=
      h 7 2 (by norm_num) (by norm_num)
        ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset ℕ)) hsub hint hsh hc
    have hmem := hstar (Audit.A3081s12.cSet 2) hc
    rw [hfix] at hmem
    unfold Audit.A3081s12.starFam at hmem
    simp only [Finset.mem_filter] at hmem
    rw [hceq2] at hmem
    simp at hmem
  exact iff_of_false h1 h2

end Sub.S3081s12
