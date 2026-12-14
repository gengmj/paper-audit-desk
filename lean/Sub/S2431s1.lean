import Mathlib
import Audit.A2431
import Audit.A2431s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2431s1

theorem solution : Audit.A2431.claim_1 ↔ Audit.A2431s1.claim_1 := by
  have hA : ¬ Audit.A2431.claim_1 := by
    intro h
    have h4 := (h 4 (by norm_num)).1
    have hz : Audit.A2431.reportCount 4 6 = 0 := by decide
    have h6 : Nat.factorial (4 - 1) = 6 := rfl
    rw [h6, hz] at h4
    norm_num at h4
  have hS : ¬ Audit.A2431s1.claim_1 := by
    intro h
    have h4 := (h 4 (by norm_num)).1
    have h6 : Nat.factorial (4 - 1) = 6 := rfl
    rw [h6] at h4
    have hle : ∀ π : Equiv.Perm (Fin 4), Audit.A2431s1.occ12 π ≤ 4 := by
      intro π
      have hz : ∀ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 =>
          p.1 < p.2 ∧ π p.1 < π p.2 ∧
          (∀ c : Fin 4, ¬ c < p.1) ∧
          (∀ c : Fin 4, ¬ (p.1 < c ∧ c < p.2 ∧ π c < π p.1)) ∧
          (∀ c : Fin 4, ¬ (p.2 < c ∧ π c < π p.1))), p.1 = 0 := by
        intro p hp
        have hp2 := (Finset.mem_filter.mp hp).2
        obtain ⟨-, -, hmin, -, -⟩ := hp2
        by_contra hne
        have hpos : 0 < p.1.val :=
          Nat.pos_of_ne_zero (fun hv => hne (Fin.ext (by simp [hv])))
        have hlt : (0 : Fin 4) < p.1 := by exact hpos
        exact hmin 0 hlt
      unfold Audit.A2431s1.occ12
      calc (Finset.univ.filter (fun p : Fin 4 × Fin 4 =>
              p.1 < p.2 ∧ π p.1 < π p.2 ∧
              (∀ c : Fin 4, ¬ c < p.1) ∧
              (∀ c : Fin 4, ¬ (p.1 < c ∧ c < p.2 ∧ π c < π p.1)) ∧
              (∀ c : Fin 4, ¬ (p.2 < c ∧ π c < π p.1)))).card
            ≤ (Finset.univ : Finset (Fin 4)).card := by
            apply Finset.card_le_card_of_injOn (fun p => p.2)
            · intro p hp
              exact Finset.mem_univ _
            · intro a ha b hb hab
              have ha0 := hz a ha
              have hb0 := hz b hb
              exact Prod.ext_iff.mpr ⟨by rw [ha0, hb0], hab⟩
        _ = 4 := by simp
    have hempty : Finset.univ.filter (fun π : Equiv.Perm (Fin 4) =>
        Audit.A2431s1.occ12 π = 6) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro π hπ
      have hπ2 := (Finset.mem_filter.mp hπ).2
      have hleπ := hle π
      omega
    rw [hempty] at h4
    simp at h4
  exact iff_of_false hA hS

end Sub.S2431s1
