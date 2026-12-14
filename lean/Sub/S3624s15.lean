import Mathlib
import Audit.A3624
import Audit.A3624s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3624s15

theorem solution : Audit.A3624.claim_15 ↔ Audit.A3624s15.claim_1 := by
  have hA : Audit.A3624.claim_15 := by
    intro n α hα D β hβ
    have hpt : ∀ x ∈ Finset.univ \ D, (α x) ^ 2 ≤ β * α x := by
      intro x hx
      have hx' : x ∉ D := (Finset.mem_sdiff.mp hx).2
      calc (α x) ^ 2 = α x * α x := by ring
        _ ≤ β * α x := mul_le_mul_of_nonneg_right (hβ x hx') (hα x)
    calc ∑ x ∈ Finset.univ \ D, (α x) ^ 2
        ≤ ∑ x ∈ Finset.univ \ D, β * α x := Finset.sum_le_sum hpt
      _ = β * ∑ x ∈ Finset.univ \ D, α x := by rw [Finset.mul_sum]
  have hB : Audit.A3624s15.claim_1 := by
    intro n r D α hD hsum hα hβ
    have hβnn : 0 ≤ ((Real.log (n : ℝ)) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    have hpt : ∀ x ∈ Finset.range n \ D,
        (α x) ^ 2 ≤ ((Real.log (n : ℝ)) ^ 2)⁻¹ * α x := by
      intro x hx
      calc (α x) ^ 2 = α x * α x := by ring
        _ ≤ ((Real.log (n : ℝ)) ^ 2)⁻¹ * α x :=
          mul_le_mul_of_nonneg_right (hβ x hx) (hα x)
    have hsub : ∑ x ∈ Finset.range n \ D, α x ≤ ∑ x ∈ Finset.range n, α x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hα x)
    calc ∑ x ∈ Finset.range n \ D, (α x) ^ 2
        ≤ ∑ x ∈ Finset.range n \ D, ((Real.log (n : ℝ)) ^ 2)⁻¹ * α x :=
          Finset.sum_le_sum hpt
      _ = ((Real.log (n : ℝ)) ^ 2)⁻¹ * ∑ x ∈ Finset.range n \ D, α x := by
          rw [Finset.mul_sum]
      _ ≤ ((Real.log (n : ℝ)) ^ 2)⁻¹ * ∑ x ∈ Finset.range n, α x :=
          mul_le_mul_of_nonneg_left hsub hβnn
      _ = ((Real.log (n : ℝ)) ^ 2)⁻¹ * (r : ℝ) := by rw [hsum]
      _ = (r : ℝ) * ((Real.log (n : ℝ)) ^ 2)⁻¹ := mul_comm _ _
  exact ⟨fun _ => hB, fun _ => hA⟩

end Sub.S3624s15
