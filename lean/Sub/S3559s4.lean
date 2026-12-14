import Mathlib
import Audit.A3559
import Audit.A3559s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3559s4

theorem solution : Audit.A3559.claim_4 ↔ Audit.A3559s4.claim_1 := by
  have prod_form : ∀ (a m : ℕ),
      (∏ s ∈ Finset.range m, (a + m - s)) * a.factorial = (a + m).factorial := by
    intro a m
    induction m with
    | zero =>
        simp
    | succ m ih =>
        have hinner :
            (∏ s ∈ Finset.range m, (a + (m + 1) - (s + 1))) =
              ∏ s ∈ Finset.range m, (a + m - s) := by
          apply Finset.prod_congr rfl
          intro s hs
          omega
        have hprod :
            (∏ s ∈ Finset.range (m + 1), (a + (m + 1) - s)) =
              (a + (m + 1)) * (∏ s ∈ Finset.range m, (a + m - s)) := by
          rw [Finset.prod_range_succ', hinner]
          simp [mul_comm]
        have hstep : a + (m + 1) = (a + m) + 1 := by ring
        rw [hprod, hstep, Nat.factorial_succ, ← ih]
        ring
  have hook_eq : ∀ (L M : ℕ), 2 * M ≤ L →
      ((Audit.A3559.hookProd2Row (L - M) M : ℕ) : ℚ) =
        Audit.A3559s4.hook_prod L M := by
    intro L M h2
    have hrange : L - M - M = L - 2 * M := by omega
    unfold Audit.A3559.hookProd2Row Audit.A3559s4.hook_prod
    rw [hrange]
    simp only [Nat.cast_mul, Nat.cast_prod]
  have hook_pos_nat : ∀ (L M : ℕ), 2 * M ≤ L →
      0 < Audit.A3559.hookProd2Row (L - M) M := by
    intro L M h2
    unfold Audit.A3559.hookProd2Row
    apply mul_pos
    apply mul_pos
    · apply Finset.prod_pos
      intro s hs
      rw [Finset.mem_range] at hs
      omega
    · apply Finset.prod_pos
      intro s hs
      rw [Finset.mem_range] at hs
      omega
    · apply Finset.prod_pos
      intro s hs
      rw [Finset.mem_range] at hs
      omega
  have hook_ne_rat : ∀ (L M : ℕ), 2 * M ≤ L →
      Audit.A3559s4.hook_prod L M ≠ 0 := by
    intro L M h2
    rw [← hook_eq L M h2]
    exact_mod_cast (ne_of_gt (hook_pos_nat L M h2))
  have hook_pos_rat : ∀ (L M : ℕ), 2 * M ≤ L →
      0 < Audit.A3559s4.hook_prod L M := by
    intro L M h2
    rw [← hook_eq L M h2]
    exact_mod_cast hook_pos_nat L M h2
  have hook_formula_nat : ∀ (L M : ℕ), 2 * M ≤ L →
      Audit.A3559.hookProd2Row (L - M) M * (L - 2 * M + 1) =
        M.factorial * (L - M + 1).factorial := by
    intro L M h2
    have hrange : L - M - M = L - 2 * M := by omega
    have hP1prod :
        (∏ s ∈ Finset.range M, (L - M - s + 1)) =
          ∏ s ∈ Finset.range M, ((L - 2 * M + 1) + M - s) := by
      apply Finset.prod_congr rfl
      intro s hs
      rw [Finset.mem_range] at hs
      omega
    have hP1 :
        (∏ s ∈ Finset.range M, (L - M - s + 1)) * (L - 2 * M + 1).factorial =
          (L - M + 1).factorial := by
      have h := prod_form (L - 2 * M + 1) M
      have haM : (L - 2 * M + 1) + M = L - M + 1 := by omega
      rw [← hP1prod, haM] at h
      exact h
    have hP2 :
        (∏ s ∈ Finset.range (L - M - M), (L - M - M - s)) =
          (L - 2 * M).factorial := by
      have h := prod_form 0 (L - 2 * M)
      simp only [Nat.factorial_zero, mul_one, zero_add] at h
      rw [hrange]
      exact h
    have hP3 :
        (∏ s ∈ Finset.range M, (M - s)) = M.factorial := by
      have h := prod_form 0 M
      simp only [Nat.factorial_zero, mul_one, zero_add] at h
      exact h
    have haf :
        (L - 2 * M + 1).factorial =
          (L - 2 * M + 1) * (L - 2 * M).factorial := by
      have hstep : L - 2 * M + 1 = (L - 2 * M) + 1 := by omega
      rw [hstep, Nat.factorial_succ]
    unfold Audit.A3559.hookProd2Row
    rw [hP2, hP3, ← hP1, haf]
    ring
  have hook_formula_rat : ∀ (L M : ℕ), 2 * M ≤ L →
      Audit.A3559s4.hook_prod L M =
        ((M.factorial : ℕ) : ℚ) * (((L - M + 1).factorial : ℕ) : ℚ) /
          ((L - 2 * M + 1 : ℕ) : ℚ) := by
    intro L M h2
    have hnat := hook_formula_nat L M h2
    have hcast :
        ((Audit.A3559.hookProd2Row (L - M) M : ℕ) : ℚ) *
            ((L - 2 * M + 1 : ℕ) : ℚ) =
          ((M.factorial : ℕ) : ℚ) * (((L - M + 1).factorial : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [hook_eq L M h2] at hcast
    have ha_ne : ((L - 2 * M + 1 : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    rw [eq_div_iff ha_ne]
    exact hcast
  constructor
  · intro h L M hM1 hML hMle
    have h2 : 2 * M ≤ L := by omega
    obtain ⟨hle, heq⟩ := h L M hM1 h2
    have hcast :
        (((Nat.choose L M - Nat.choose L (M - 1) : ℕ)) : ℚ) *
            ((Audit.A3559.hookProd2Row (L - M) M : ℕ) : ℚ) =
          ((L.factorial : ℕ) : ℚ) := by
      have hcc := congrArg (fun n : ℕ => (n : ℚ)) heq
      simp only [Nat.cast_mul] at hcc
      exact hcc.symm
    rw [Nat.cast_sub hle, hook_eq L M h2] at hcast
    constructor
    · rw [eq_div_iff (hook_ne_rat L M h2)]
      exact hcast
    · exact hook_formula_rat L M h2
  · intro h L M hM1 h2
    have hML : M ≤ L := by omega
    have hMle : M ≤ L - M := by omega
    obtain ⟨h1eq, _h2eq⟩ := h L M hM1 hML hMle
    have hpos : 0 < Audit.A3559s4.hook_prod L M := hook_pos_rat L M h2
    have hdivpos :
        0 < ((L.factorial : ℕ) : ℚ) / Audit.A3559s4.hook_prod L M := by
      apply div_pos _ hpos
      exact_mod_cast Nat.factorial_pos L
    have hle_rat :
        ((Nat.choose L (M - 1) : ℕ) : ℚ) ≤ ((Nat.choose L M : ℕ) : ℚ) := by
      linarith
    have hle : Nat.choose L (M - 1) ≤ Nat.choose L M := by
      exact_mod_cast hle_rat
    have hmul :
        (((Nat.choose L M : ℕ) : ℚ) - ((Nat.choose L (M - 1) : ℕ) : ℚ)) *
            Audit.A3559s4.hook_prod L M =
          ((L.factorial : ℕ) : ℚ) := by
      rw [h1eq]
      exact div_mul_cancel₀ _ (hook_ne_rat L M h2)
    rw [← Nat.cast_sub hle, ← hook_eq L M h2] at hmul
    have hnat :
        (Nat.choose L M - Nat.choose L (M - 1)) *
            Audit.A3559.hookProd2Row (L - M) M =
          L.factorial := by
      exact_mod_cast hmul
    exact ⟨hle, hnat.symm⟩

end Sub.S3559s4
