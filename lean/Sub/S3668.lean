import Mathlib
import Audit.A2693

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3668

open Audit.A2693

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pa_hDisj6 : ∀ s t : Fin 6, s ≠ t → Disjoint (block6 s) (block6 t) := by
  decide

theorem pa_block6_eq_of_mem {s t : Fin 6} {x : Fin 4 → ZMod 4}
    (hx : x ∈ block6 s) (hy : x ∈ block6 t) : s = t := by
  by_contra h
  exact Finset.disjoint_left.mp (pa_hDisj6 s t h) hx hy

def pa_dFB (s t : Fin 6) : Bool :=
  decide (∀ x ∈ block6 s, ∀ y ∈ block6 t, x ≠ y → ∃ i, x i - y i = 2)

def pa_nFB (s t : Fin 6) : Bool :=
  decide (∀ x ∈ block6 s, ∀ y ∈ block6 t, x ≠ y → ∃ i j, i ≠ j ∧ x i ≠ y i ∧ x j ≠ y j)

theorem pa_dF_of_dFB {s t : Fin 6} (h : pa_dFB s t = true) :
    ∀ x ∈ block6 s, ∀ y ∈ block6 t, x ≠ y → ∃ i, x i - y i = 2 :=
  of_decide_eq_true h

theorem pa_nF_of_nFB {s t : Fin 6} (h : pa_nFB s t = true) :
    ∀ x ∈ block6 s, ∀ y ∈ block6 t, x ≠ y → ∃ i j, i ≠ j ∧ x i ≠ y i ∧ x j ≠ y j :=
  of_decide_eq_true h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pa_pat_C1 : ∀ p ∈ pats10, ∀ p' ∈ pats10,
    (val6 (p 0) - val6 (p' 0) = 2 ∨ val6 (p 3) - val6 (p' 3) = 2 ∨
      pa_dFB (p 1) (p' 1) = true ∨ pa_dFB (p 2) (p' 2) = true) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pa_pat_C2 : ∀ p ∈ pats10, ∀ p' ∈ pats10, p 2 = p' 2 →
    (val6 (p 0) - val6 (p' 0) = 2 ∨ val6 (p 3) - val6 (p' 3) = 2 ∨ pa_dFB (p 1) (p' 1) = true) ∧
    (val6 (p 0) ≠ val6 (p' 0) ∨ val6 (p 3) ≠ val6 (p' 3) ∨ pa_nFB (p 1) (p' 1) = true) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pa_pat_C3 : ∀ p ∈ pats10, ∀ p' ∈ pats10, p 1 = p' 1 →
    (val6 (p 0) - val6 (p' 0) = 2 ∨ val6 (p 3) - val6 (p' 3) = 2 ∨ pa_dFB (p 2) (p' 2) = true) ∧
    (val6 (p 0) ≠ val6 (p' 0) ∨ val6 (p 3) ≠ val6 (p' 3) ∨ pa_nFB (p 2) (p' 2) = true) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem pa_pat_C4 : ∀ p ∈ pats10, ∀ p' ∈ pats10, p ≠ p' → p 1 = p' 1 → p 2 = p' 2 →
    val6 (p 0) ≠ val6 (p' 0) ∧ val6 (p 3) ≠ val6 (p' 3) ∧
    (val6 (p 0) - val6 (p' 0) = 2 ∨ val6 (p 3) - val6 (p' 3) = 2) := by
  decide

theorem pa_sub10_zero (p : Fin 4 → Fin 6) (w1 w2 : Fin 4 → ZMod 4) :
    subst10Fun p w1 w2 0 = val6 (p 0) := rfl

theorem pa_sub10_nine (p : Fin 4 → Fin 6) (w1 w2 : Fin 4 → ZMod 4) :
    subst10Fun p w1 w2 9 = val6 (p 3) := rfl

theorem pa_sub10_w1 (p : Fin 4 → Fin 6) (w1 w2 : Fin 4 → ZMod 4) (i : Fin 4)
    (h : i.val + 1 < 10) : subst10Fun p w1 w2 ⟨i.val + 1, h⟩ = w1 i := by
  fin_cases i <;> rfl

theorem pa_sub10_w2 (p : Fin 4 → Fin 6) (w1 w2 : Fin 4 → ZMod 4) (i : Fin 4)
    (h : i.val + 5 < 10) : subst10Fun p w1 w2 ⟨i.val + 5, h⟩ = w2 i := by
  fin_cases i <;> rfl

theorem pa_D_of {p p' : Fin 4 → Fin 6} {w1 w2 w1' w2' : Fin 4 → ZMod 4}
    (hp : p ∈ pats10) (hp' : p' ∈ pats10)
    (hw1 : w1 ∈ block6 (p 1)) (hw2 : w2 ∈ block6 (p 2))
    (hw1' : w1' ∈ block6 (p' 1)) (hw2' : w2' ∈ block6 (p' 2))
    (hne : subst10Fun p w1 w2 ≠ subst10Fun p' w1' w2') :
    ∃ i, subst10Fun p w1 w2 i - subst10Fun p' w1' w2' i = 2 := by
  by_cases h1 : w1 = w1'
  · have hp1 : p 1 = p' 1 := pa_block6_eq_of_mem hw1 (by rw [h1]; exact hw1')
    by_cases h2 : w2 = w2'
    · have hp2 : p 2 = p' 2 := pa_block6_eq_of_mem hw2 (by rw [h2]; exact hw2')
      have hpp : p ≠ p' := by
        intro heq
        subst heq
        exact hne (by rw [h1, h2])
      have h4 := pa_pat_C4 p hp p' hp' hpp hp1 hp2
      rcases h4.2.2 with hd | hd
      · exact ⟨0, by rw [pa_sub10_zero, pa_sub10_zero]; exact hd⟩
      · exact ⟨9, by rw [pa_sub10_nine, pa_sub10_nine]; exact hd⟩
    · have h3 := pa_pat_C3 p hp p' hp' hp1
      rcases h3.1 with hd | hd | hd
      · exact ⟨0, by rw [pa_sub10_zero, pa_sub10_zero]; exact hd⟩
      · exact ⟨9, by rw [pa_sub10_nine, pa_sub10_nine]; exact hd⟩
      · obtain ⟨i, hi⟩ := pa_dF_of_dFB hd w2 hw2 w2' hw2' h2
        exact ⟨⟨i.val + 5, by omega⟩, by rw [pa_sub10_w2, pa_sub10_w2]; exact hi⟩
  · by_cases h2 : w2 = w2'
    · have hp2 : p 2 = p' 2 := pa_block6_eq_of_mem hw2 (by rw [h2]; exact hw2')
      have h2' := pa_pat_C2 p hp p' hp' hp2
      rcases h2'.1 with hd | hd | hd
      · exact ⟨0, by rw [pa_sub10_zero, pa_sub10_zero]; exact hd⟩
      · exact ⟨9, by rw [pa_sub10_nine, pa_sub10_nine]; exact hd⟩
      · obtain ⟨i, hi⟩ := pa_dF_of_dFB hd w1 hw1 w1' hw1' h1
        exact ⟨⟨i.val + 1, by omega⟩, by rw [pa_sub10_w1, pa_sub10_w1]; exact hi⟩
    · have h1' := pa_pat_C1 p hp p' hp'
      rcases h1' with hd | hd | hd | hd
      · exact ⟨0, by rw [pa_sub10_zero, pa_sub10_zero]; exact hd⟩
      · exact ⟨9, by rw [pa_sub10_nine, pa_sub10_nine]; exact hd⟩
      · obtain ⟨i, hi⟩ := pa_dF_of_dFB hd w1 hw1 w1' hw1' h1
        exact ⟨⟨i.val + 1, by omega⟩, by rw [pa_sub10_w1, pa_sub10_w1]; exact hi⟩
      · obtain ⟨i, hi⟩ := pa_dF_of_dFB hd w2 hw2 w2' hw2' h2
        exact ⟨⟨i.val + 5, by omega⟩, by rw [pa_sub10_w2, pa_sub10_w2]; exact hi⟩

theorem pa_N_of {p p' : Fin 4 → Fin 6} {w1 w2 w1' w2' : Fin 4 → ZMod 4}
    (hp : p ∈ pats10) (hp' : p' ∈ pats10)
    (hw1 : w1 ∈ block6 (p 1)) (hw2 : w2 ∈ block6 (p 2))
    (hw1' : w1' ∈ block6 (p' 1)) (hw2' : w2' ∈ block6 (p' 2))
    (hne : subst10Fun p w1 w2 ≠ subst10Fun p' w1' w2') :
    ∃ i j, i ≠ j ∧ subst10Fun p w1 w2 i ≠ subst10Fun p' w1' w2' i ∧
      subst10Fun p w1 w2 j ≠ subst10Fun p' w1' w2' j := by
  by_cases h1 : w1 = w1'
  · have hp1 : p 1 = p' 1 := pa_block6_eq_of_mem hw1 (by rw [h1]; exact hw1')
    by_cases h2 : w2 = w2'
    · have hp2 : p 2 = p' 2 := pa_block6_eq_of_mem hw2 (by rw [h2]; exact hw2')
      have hpp : p ≠ p' := by
        intro heq
        subst heq
        exact hne (by rw [h1, h2])
      have h4 := pa_pat_C4 p hp p' hp' hpp hp1 hp2
      refine ⟨0, 9, by decide, ?_, ?_⟩
      · rw [pa_sub10_zero, pa_sub10_zero]; exact h4.1
      · rw [pa_sub10_nine, pa_sub10_nine]; exact h4.2.1
    · have h3 := pa_pat_C3 p hp p' hp' hp1
      obtain ⟨b, hb⟩ := Function.ne_iff.mp h2
      rcases h3.2 with hn | hn | hn
      · refine ⟨0, ⟨b.val + 5, by omega⟩, ?_, ?_, ?_⟩
        · intro hcon
          have hv : 0 = b.val + 5 := congrArg Fin.val hcon
          omega
        · rw [pa_sub10_zero, pa_sub10_zero]; exact hn
        · rw [pa_sub10_w2, pa_sub10_w2]; exact hb
      · refine ⟨9, ⟨b.val + 5, by omega⟩, ?_, ?_, ?_⟩
        · intro hcon
          have hv : 9 = b.val + 5 := congrArg Fin.val hcon
          omega
        · rw [pa_sub10_nine, pa_sub10_nine]; exact hn
        · rw [pa_sub10_w2, pa_sub10_w2]; exact hb
      · obtain ⟨i, j, hij, hi, hj⟩ := pa_nF_of_nFB hn w2 hw2 w2' hw2' h2
        refine ⟨⟨i.val + 5, by omega⟩, ⟨j.val + 5, by omega⟩, ?_, ?_, ?_⟩
        · intro hcon
          have hv : i.val + 5 = j.val + 5 := congrArg Fin.val hcon
          exact hij (Fin.ext (by omega))
        · rw [pa_sub10_w2, pa_sub10_w2]; exact hi
        · rw [pa_sub10_w2, pa_sub10_w2]; exact hj
  · by_cases h2 : w2 = w2'
    · have hp2 : p 2 = p' 2 := pa_block6_eq_of_mem hw2 (by rw [h2]; exact hw2')
      have h2' := pa_pat_C2 p hp p' hp' hp2
      obtain ⟨a, ha⟩ := Function.ne_iff.mp h1
      rcases h2'.2 with hn | hn | hn
      · refine ⟨⟨a.val + 1, by omega⟩, 0, ?_, ?_, ?_⟩
        · intro hcon
          have hv : a.val + 1 = 0 := congrArg Fin.val hcon
          omega
        · rw [pa_sub10_w1, pa_sub10_w1]; exact ha
        · rw [pa_sub10_zero, pa_sub10_zero]; exact hn
      · refine ⟨⟨a.val + 1, by omega⟩, 9, ?_, ?_, ?_⟩
        · intro hcon
          have hv : a.val + 1 = 9 := congrArg Fin.val hcon
          omega
        · rw [pa_sub10_w1, pa_sub10_w1]; exact ha
        · rw [pa_sub10_nine, pa_sub10_nine]; exact hn
      · obtain ⟨i, j, hij, hi, hj⟩ := pa_nF_of_nFB hn w1 hw1 w1' hw1' h1
        refine ⟨⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩, ?_, ?_, ?_⟩
        · intro hcon
          have hv : i.val + 1 = j.val + 1 := congrArg Fin.val hcon
          exact hij (Fin.ext (by omega))
        · rw [pa_sub10_w1, pa_sub10_w1]; exact hi
        · rw [pa_sub10_w1, pa_sub10_w1]; exact hj
    · obtain ⟨a, ha⟩ := Function.ne_iff.mp h1
      obtain ⟨b, hb⟩ := Function.ne_iff.mp h2
      refine ⟨⟨a.val + 1, by omega⟩, ⟨b.val + 5, by omega⟩, ?_, ?_, ?_⟩
      · intro hcon
        have hv : a.val + 1 = b.val + 5 := congrArg Fin.val hcon
        omega
      · rw [pa_sub10_w1, pa_sub10_w1]; exact ha
      · rw [pa_sub10_w2, pa_sub10_w2]; exact hb

theorem pa_clique10 : cliqueGs subst10Set := by
  intro v hv v' hv' hne
  unfold subst10Set at hv hv'
  rw [Finset.mem_biUnion] at hv hv'
  obtain ⟨p, hp, hv⟩ := hv
  obtain ⟨p', hp', hv'⟩ := hv'
  rw [Finset.mem_image] at hv hv'
  obtain ⟨⟨w1, w2⟩, hw, rfl⟩ := hv
  obtain ⟨⟨w1', w2'⟩, hw', rfl⟩ := hv'
  rw [Finset.mem_product] at hw hw'
  obtain ⟨hw1, hw2⟩ := hw
  obtain ⟨hw1', hw2'⟩ := hw'
  exact ⟨pa_D_of hp hp' hw1 hw2 hw1' hw2' hne, pa_N_of hp hp' hw1 hw2 hw1' hw2' hne⟩

theorem pa_fiber_card (p : Fin 4 → Fin 6) :
    ((block6 (p 1) ×ˢ block6 (p 2)).image (fun ww => subst10Fun p ww.1 ww.2)).card =
      (block6 (p 1)).card * (block6 (p 2)).card := by
  rw [Finset.card_image_of_injOn, Finset.card_product]
  intro ⟨w1, w2⟩ _ ⟨w1', w2'⟩ _ h
  have e1 : w1 = w1' := funext fun i => by
    have hh := congrFun h ⟨i.val + 1, by omega⟩
    simpa [pa_sub10_w1] using hh
  have e2 : w2 = w2' := funext fun i => by
    have hh := congrFun h ⟨i.val + 5, by omega⟩
    simpa [pa_sub10_w2] using hh
  rw [e1, e2]

theorem pa_fiber_disj : ∀ p ∈ pats10, ∀ p' ∈ pats10, p ≠ p' →
    Disjoint ((block6 (p 1) ×ˢ block6 (p 2)).image (fun ww => subst10Fun p ww.1 ww.2))
      ((block6 (p' 1) ×ˢ block6 (p' 2)).image (fun ww => subst10Fun p' ww.1 ww.2)) := by
  intro p hp p' hp' hpp
  rw [Finset.disjoint_left]
  intro v hv hv'
  rw [Finset.mem_image] at hv hv'
  obtain ⟨⟨w1, w2⟩, hw, hvw⟩ := hv
  obtain ⟨⟨w1', w2'⟩, hw', hvw'⟩ := hv'
  rw [Finset.mem_product] at hw hw'
  obtain ⟨hw1, hw2⟩ := hw
  obtain ⟨hw1', hw2'⟩ := hw'
  have heq : subst10Fun p w1 w2 = subst10Fun p' w1' w2' := hvw.trans hvw'.symm
  have e1 : w1 = w1' := funext fun i => by
    have hh := congrFun heq ⟨i.val + 1, by omega⟩
    simpa [pa_sub10_w1] using hh
  have e2 : w2 = w2' := funext fun i => by
    have hh := congrFun heq ⟨i.val + 5, by omega⟩
    simpa [pa_sub10_w2] using hh
  have e0 : val6 (p 0) = val6 (p' 0) := by
    have hh := congrFun heq 0
    simpa [pa_sub10_zero] using hh
  have hp1 : p 1 = p' 1 := pa_block6_eq_of_mem hw1 (by rw [e1]; exact hw1')
  have hp2 : p 2 = p' 2 := pa_block6_eq_of_mem hw2 (by rw [e2]; exact hw2')
  exact (pa_pat_C4 p hp p' hp' hpp hp1 hp2).1 e0

theorem pa_card10 : subst10Set.card = 2^10 := by
  unfold subst10Set
  rw [Finset.card_biUnion pa_fiber_disj]
  rw [Finset.sum_congr rfl (fun p _ => pa_fiber_card p)]
  decide

theorem solution : Audit.A2693.claim_8 := ⟨pa_clique10, pa_card10⟩

end Sub.S3668
