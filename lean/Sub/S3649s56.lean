import Mathlib
import Audit.A3649
import Audit.A3649s56

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3649s56

theorem solution : Audit.A3649.claim_56 ↔ Audit.A3649s56.claim_1 := by
  constructor
  · intro _
    intro n G _ hsub
    obtain ⟨hdiff, w, hw⟩ := hsub
    have hn : 0 < n := by
      have hlt := w.isLt
      omega
    have hle_max : ∀ v : Fin n, Audit.A3649s56.degOf G v ≤ Audit.A3649s56.maxDegOf G := by
      intro v
      unfold Audit.A3649s56.maxDegOf
      exact Finset.le_sup (Finset.mem_univ v)
    have hle_min : ∀ v : Fin n, Audit.A3649s56.minDegOf G ≤ Audit.A3649s56.degOf G v := by
      intro v
      unfold Audit.A3649s56.minDegOf
      rw [dif_pos hn]
      apply Finset.min'_le
      apply Finset.mem_image.mpr
      exact ⟨v, Finset.mem_univ v, rfl⟩
    have hmin_mem : ∃ v : Fin n, Audit.A3649s56.degOf G v = Audit.A3649s56.minDegOf G := by
      unfold Audit.A3649s56.minDegOf
      rw [dif_pos hn]
      have hm := Finset.min'_mem (Finset.univ.image (Audit.A3649s56.degOf G)) (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩))
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hm
      exact ⟨v, hv⟩
    by_cases hex : ∃ x : Fin n, x ≠ w
    · obtain ⟨x0, hx0⟩ := hex
      have hmax_eq : Audit.A3649s56.maxDegOf G = max (Audit.A3649s56.degOf G x0) (Audit.A3649s56.degOf G w) := by
        apply le_antisymm
        · unfold Audit.A3649s56.maxDegOf
          apply Finset.sup_le
          intro v _
          by_cases hv : v = w
          · subst hv
            exact le_max_right _ _
          · have hdeg : Audit.A3649s56.degOf G v = Audit.A3649s56.degOf G x0 := hw v x0 hv hx0
            rw [hdeg]
            exact le_max_left _ _
        · exact max_le (hle_max x0) (hle_max w)
      have hmin_eq : Audit.A3649s56.minDegOf G = min (Audit.A3649s56.degOf G x0) (Audit.A3649s56.degOf G w) := by
        apply le_antisymm
        · exact le_min (hle_min x0) (hle_min w)
        · obtain ⟨v, hv⟩ := hmin_mem
          rw [← hv]
          by_cases hvw : v = w
          · subst hvw
            exact min_le_right _ _
          · have hdeg : Audit.A3649s56.degOf G v = Audit.A3649s56.degOf G x0 := hw v x0 hvw hx0
            rw [hdeg]
            exact min_le_left _ _
      rw [hmax_eq, hmin_eq] at hdiff
      by_cases hlt : Audit.A3649s56.degOf G x0 < Audit.A3649s56.degOf G w
      · have hmax2 : Audit.A3649s56.maxDegOf G = Audit.A3649s56.degOf G w := by
          rw [hmax_eq]
          exact max_eq_right hlt.le
        have hmin2 : Audit.A3649s56.minDegOf G = Audit.A3649s56.degOf G x0 := by
          rw [hmin_eq]
          exact min_eq_left hlt.le
        refine Or.inl ⟨w, ?_, ?_⟩
        · rw [hmax2]
        · intro y hy
          by_cases hyw : y = w
          · exact hyw
          · exfalso
            have hdeg : Audit.A3649s56.degOf G y = Audit.A3649s56.degOf G x0 := hw y x0 hyw hx0
            rw [hmax2] at hy
            omega
      · have hba : Audit.A3649s56.degOf G w ≤ Audit.A3649s56.degOf G x0 := le_of_not_gt hlt
        have hlt2 : Audit.A3649s56.degOf G w < Audit.A3649s56.degOf G x0 := by omega
        have hmax2 : Audit.A3649s56.maxDegOf G = Audit.A3649s56.degOf G x0 := by
          rw [hmax_eq]
          exact max_eq_left hba
        have hmin2 : Audit.A3649s56.minDegOf G = Audit.A3649s56.degOf G w := by
          rw [hmin_eq]
          exact min_eq_right hba
        refine Or.inr ⟨w, ?_, ?_⟩
        · rw [hmin2]
        · intro y hy
          by_cases hyw : y = w
          · exact hyw
          · exfalso
            have hdeg : Audit.A3649s56.degOf G y = Audit.A3649s56.degOf G x0 := hw y x0 hyw hx0
            rw [hmin2] at hy
            omega
    · push_neg at hex
      have hmax_eq : Audit.A3649s56.maxDegOf G = Audit.A3649s56.degOf G w := by
        apply le_antisymm
        · unfold Audit.A3649s56.maxDegOf
          apply Finset.sup_le
          intro v _
          rw [hex v]
        · exact hle_max w
      have hmin_eq : Audit.A3649s56.minDegOf G = Audit.A3649s56.degOf G w := by
        apply le_antisymm
        · exact hle_min w
        · obtain ⟨v, hv⟩ := hmin_mem
          rw [← hv, hex v]
      rw [hmax_eq, hmin_eq] at hdiff
      simp at hdiff
  · intro _
    intro V _ _ _ G _ _ hsub
    obtain ⟨hgap, hhigh⟩ := hsub
    have hgap' : G.maxDegree = G.minDegree + 1 := hgap
    have hmem : ∀ v : V, v ∈ Audit.A3649.high G ↔ G.degree v = G.maxDegree := by
      intro v
      unfold Audit.A3649.high
      simp
    have hmin_le : ∀ v : V, G.minDegree ≤ G.degree v := fun v => G.minDegree_le_degree v
    have hmax_le : ∀ v : V, G.degree v ≤ G.maxDegree := fun v => G.degree_le_maxDegree v
    rcases hhigh with hc | hc
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
      have hu_deg : G.degree u = G.maxDegree := by
        apply (hmem u).mp
        rw [hu]
        exact Finset.mem_singleton_self u
      refine Or.inl ⟨u, ⟨?_, ?_⟩⟩
      · rw [hu_deg, hgap']
      · intro v hv
        have hne : G.degree v ≠ G.maxDegree := by
          intro hdeg
          have hvmem : v ∈ Audit.A3649.high G := (hmem v).mpr hdeg
          rw [hu] at hvmem
          exact hv (Finset.mem_singleton.mp hvmem)
        have h1 := hmin_le v
        have h2 := hmax_le v
        omega
    · have hcard_sdiff : (Finset.univ \ Audit.A3649.high G).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        exact hc
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hu_not : u ∉ Audit.A3649.high G := by
        have humem : u ∈ Finset.univ \ Audit.A3649.high G := by
          rw [hu]
          exact Finset.mem_singleton_self u
        exact (Finset.mem_sdiff.mp humem).2
      have hu_ne : G.degree u ≠ G.maxDegree := by
        intro hdeg
        exact hu_not ((hmem u).mpr hdeg)
      refine Or.inr ⟨u, ⟨?_, ?_⟩⟩
      · have h1 := hmin_le u
        have h2 := hmax_le u
        omega
      · intro v hv
        have hvmem : v ∈ Audit.A3649.high G := by
          by_contra hnot
          have hvmem2 : v ∈ Finset.univ \ Audit.A3649.high G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
          rw [hu] at hvmem2
          exact hv (Finset.mem_singleton.mp hvmem2)
        exact (hmem v).mp hvmem

end Sub.S3649s56
