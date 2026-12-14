import Mathlib
import Audit.A3730
import Audit.A3730s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3730s1

theorem solution : Audit.A3730.claim_1 ↔ Audit.A3730s1.claim_1 := by
  have hA : ¬ Audit.A3730.claim_1 := by
    intro h
    let M : Audit.A3730.MDPStruct Unit Unit :=
      { reward := fun _ _ => 0
        trans := fun _ _ _ => 1
        trans_nonneg := by
          intro s a s'
          norm_num
        trans_sum := by
          intro s a
          simp }
    let pol : ℕ → Unit → Unit → ℝ := fun _ _ _ => 1
    let q0 : Unit → Unit → ℝ := fun _ _ => 0
    have hpol : ∀ n, Audit.A3730.IsPolicyFamily (pol n) := by
      intro n s
      refine ⟨?_, ?_⟩
      · intro a
        norm_num [pol]
      · simp [pol]
    have hpos : ∀ n s a, 0 < pol n s a := by
      intro n s a
      norm_num [pol]
    have hex := h Unit Unit M pol pol pol q0 (1 / 2) 0
      hpol hpol hpos hpol (by norm_num) (by norm_num)
    rcases hex with ⟨α₀, hα⟩
    have hz := hα α₀ (le_refl α₀) Unit.unit
    have hzero : (0 : ℝ) > 0 := by
      simpa [Audit.A3730.CQLIterConst, Audit.A3730.TrueIterSeq,
        Audit.A3730.PolicyExp, pol, q0] using hz
    exact (not_lt_of_ge (le_refl (0 : ℝ))) hzero
  have hB : ¬ Audit.A3730s1.claim_1 := by
    intro h
    let M : Audit.A3730s1.MDP :=
      { State := Unit
        Action := Unit
        transition := fun _ _ _ => 0
        reward := fun _ _ => 0
        gamma := 1 / 2
        behavior := fun _ _ => 1
        Rmax := 0 }
    let E : Audit.A3730s1.ActionExpectation Unit Unit :=
      fun _ _ _ => 0
    let I : Audit.A3730s1.CQLIterates Unit Unit :=
      { mu := fun _ _ _ => 0
        hatQ := fun _ _ _ => 0
        Q := fun _ _ _ => 0 }
    have hex := h M E I (by norm_num)
      (by
        intro s a
        simp [M])
      (by
        intro s a
        simp [M])
    have hi := hex 0
    rcases hi with ⟨α, hα⟩
    rcases hα with ⟨hαpos, hαstrict⟩
    have hz := hαstrict Unit.unit
    have hzero : (0 : ℝ) > 0 := by
      simpa [E, I] using hz
    exact (not_lt_of_ge (le_refl (0 : ℝ))) hzero
  constructor
  · intro ha
    exact (hA ha).elim
  · intro hb
    exact (hB hb).elim

end Sub.S3730s1
