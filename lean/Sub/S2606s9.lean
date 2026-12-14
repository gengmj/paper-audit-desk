import Mathlib
import Audit.A2606
import Audit.A2606s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2606s9

theorem solution : Audit.A2606.claim_9 ↔ Audit.A2606s9.claim_1 := by
  have hnot : ¬ Audit.A2606s9.claim_1 := by
    intro h
    have hw1 : Audit.A2606s9.IsWeighingMatrix 1 1 (Matrix.of fun _ _ => (1 : ℝ)) := by
      refine ⟨?_, ?_⟩
      · intro i j
        exact Or.inl rfl
      · ext p q
        have hpq : p = q := Subsingleton.elim _ _
        subst hpq
        simp [Matrix.mul_apply, Fintype.sum_unique]
    have hw2 : Audit.A2606s9.IsWeighingMatrix 1 1 (Matrix.of fun _ _ => (-1 : ℝ)) := by
      refine ⟨?_, ?_⟩
      · intro i j
        exact Or.inr (Or.inl rfl)
      · ext p q
        have hpq : p = q := Subsingleton.elim _ _
        subst hpq
        simp [Matrix.mul_apply, Fintype.sum_unique]
    have hne : ((Matrix.of fun _ _ => (1 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ) ≠
        Matrix.of fun _ _ => (-1 : ℝ) := by
      intro heq
      have hh := congrFun (congrFun heq 0) 0
      simp only [Matrix.of_apply] at hh
      norm_num at hh
    have hu12 : Audit.A2606s9.UnbiasedPair 1 1 (Matrix.of fun _ _ => (1 : ℝ))
        (Matrix.of fun _ _ => (-1 : ℝ)) := by
      have hprod : ((Matrix.of fun _ _ => (1 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ) *
          ((Matrix.of fun _ _ => (-1 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ).transpose =
          Matrix.of fun _ _ => (-1 : ℝ) := by
        ext p q
        simp [Matrix.mul_apply, Fintype.sum_unique]
      show Audit.A2606s9.IsWeighingMatrix 1 1 _
      rw [hprod]
      simp only [Nat.cast_one, Real.sqrt_one, div_one, one_smul]
      exact hw2
    have hu21 : Audit.A2606s9.UnbiasedPair 1 1 (Matrix.of fun _ _ => (-1 : ℝ))
        (Matrix.of fun _ _ => (1 : ℝ)) := by
      have hprod : ((Matrix.of fun _ _ => (-1 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ) *
          ((Matrix.of fun _ _ => (1 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ).transpose =
          Matrix.of fun _ _ => (-1 : ℝ) := by
        ext p q
        simp [Matrix.mul_apply, Fintype.sum_unique]
      show Audit.A2606s9.IsWeighingMatrix 1 1 _
      rw [hprod]
      simp only [Nat.cast_one, Real.sqrt_one, div_one, one_smul]
      exact hw2
    have hleft : ∃ S : Finset (Matrix (Fin 1) (Fin 1) ℝ), S.card = 2 ∧
        (∀ W ∈ S, Audit.A2606s9.IsWeighingMatrix 1 1 W) ∧
        (∀ W1 ∈ S, ∀ W2 ∈ S, W1 ≠ W2 → Audit.A2606s9.UnbiasedPair 1 1 W1 W2) := by
      refine ⟨{Matrix.of fun _ _ => (1 : ℝ), Matrix.of fun _ _ => (-1 : ℝ)},
        Finset.card_pair hne, ?_, ?_⟩
      · intro W hW
        simp only [Finset.mem_insert, Finset.mem_singleton] at hW
        rcases hW with rfl | rfl
        · exact hw1
        · exact hw2
      · intro W₁ h1 W₂ h2 hne12
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hne12
        · exact hu12
        · exact hu21
        · exact absurd rfl hne12
    have hiff := h 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨X, hunit, hset, -⟩ := hiff.mp hleft
    have h0mem : (0 : ℝ) ∈ Audit.A2606s9.innerSet X := by
      rw [hset]
      simp
    unfold Audit.A2606s9.innerSet at h0mem
    obtain ⟨x, hx, y, hy, -, hinner⟩ := h0mem
    have hx0 : (x default) ^ 2 = 1 := by
      simpa [Audit.A2606s9.stdInner, pow_two, Fintype.sum_unique] using hunit x hx
    have hy0 : (y default) ^ 2 = 1 := by
      simpa [Audit.A2606s9.stdInner, pow_two, Fintype.sum_unique] using hunit y hy
    have hinner_eq : Audit.A2606s9.stdInner x y = x default * y default := by
      simp [Audit.A2606s9.stdInner, Fintype.sum_unique]
    rw [hinner_eq] at hinner
    rcases sq_eq_one_iff.mp hx0 with hx1 | hx1 <;>
      rcases sq_eq_one_iff.mp hy0 with hy1 | hy1 <;>
      rw [hx1, hy1] at hinner <;> norm_num at hinner
  constructor
  · intro h9
    exact absurd h9 Audit.A2606.refute_claim_9
  · intro h9s
    exact absurd h9s hnot

end Sub.S2606s9
