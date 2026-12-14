import Mathlib
import Audit.A3319
import Audit.A3319s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3319s3

theorem solution : Audit.A3319.claim_3 ↔ Audit.A3319s3.claim_1 := by
  have hnot3 : ¬ Audit.A3319.claim_3 := by
    intro h
    have hf : Audit.A3319.fVal 2 2 = 2 := by
      have hh := h 2 2 (by norm_num) (by norm_num)
      simpa using hh
    have hgen : Audit.A3319.GenPos ({(0, 0), (0, 1)} : Finset (ℝ × ℝ)) := by
      intro a ha b hb c hc hab hbc hac
      simp at ha hb hc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all
    have hcard2 : ({(0, 0), (0, 1)} : Finset (ℝ × ℝ)).card = 2 := by
      simp
    have hbad : ¬ Audit.A3319.CupCapProp 2 2 2 := by
      intro hprop
      rcases hprop _ hgen hcard2 with ⟨X, hsub, hxc, hcup⟩ | ⟨X, hsub, hxc, hcap⟩
      · have hxp : X = {(0, 0), (0, 1)} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, hxc])
        subst hxp
        obtain ⟨-, hsup⟩ := hcup
        obtain ⟨m, hm⟩ := hsup (0, 1) (by simp)
        have hle := hm (0, 0) (by simp)
        change (1 : ℝ) - m * 0 ≤ 0 - m * 0 at hle
        norm_num at hle
      · have hxp : X = {(0, 0), (0, 1)} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, hxc])
        subst hxp
        obtain ⟨-, hsup⟩ := hcap
        obtain ⟨m, hm⟩ := hsup (0, 0) (by simp)
        have hle := hm (0, 1) (by simp)
        change (1 : ℝ) - m * 0 ≤ 0 - m * 0 at hle
        norm_num at hle
    unfold Audit.A3319.fVal at hf
    by_cases hne : {N | Audit.A3319.CupCapProp 2 2 N}.Nonempty
    · have hmem := Nat.sInf_mem hne
      rw [hf] at hmem
      exact hbad hmem
    · have hempty : {N | Audit.A3319.CupCapProp 2 2 N} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      rw [hempty] at hf
      simp at hf
  have hnot1 : ¬ Audit.A3319s3.claim_1 := by
    intro h
    have hf : Audit.A3319s3.f 1 1 = 2 := by
      have hh := h 1 1
      simpa using hh
    have hgen : Audit.A3319s3.GeneralPosition ({(0, 0), (1, 0)} : Finset (ℝ × ℝ)) := by
      intro a ha b hb c hc hab hbc hac
      exfalso
      simp at ha hb hc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all
    have hcard2 : ({(0, 0), (1, 0)} : Finset (ℝ × ℝ)).card = 2 := by
      simp
    have hnocup : ∀ X : Finset (ℝ × ℝ), X.card = 1 → ¬ Audit.A3319s3.IsCup X := by
      intro X hxc hcup
      obtain ⟨-, p, hp, q, hq, hpq, -⟩ := hcup
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hxc
      subst ha
      simp at hp hq
      subst hp
      subst hq
      exact hpq rfl
    have hnocap : ∀ X : Finset (ℝ × ℝ), X.card = 1 → ¬ Audit.A3319s3.IsCap X := by
      intro X hxc hcap
      obtain ⟨-, p, hp, q, hq, hpq, -⟩ := hcap
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hxc
      subst ha
      simp at hp hq
      subst hp
      subst hq
      exact hpq rfl
    have hbad : ¬ Audit.A3319s3.admissible 1 1 2 := by
      intro hadm
      obtain ⟨-, hall⟩ := hadm
      rcases hall _ hcard2 hgen with ⟨X, -, hxc, hcup⟩ | ⟨X, -, hxc, hcap⟩
      · exact hnocup X hxc hcup
      · exact hnocap X hxc hcap
    unfold Audit.A3319s3.f at hf
    by_cases hne : {N : ℕ | Audit.A3319s3.admissible 1 1 N}.Nonempty
    · have hmem := Nat.sInf_mem hne
      rw [hf] at hmem
      exact hbad hmem
    · have hempty : {N : ℕ | Audit.A3319s3.admissible 1 1 N} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      rw [hempty] at hf
      simp at hf
  constructor
  · intro h
    exact absurd h hnot3
  · intro h
    exact absurd h hnot1

end Sub.S3319s3
