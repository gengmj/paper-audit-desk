import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3697

open scoped BigOperators
open Finset

/- Sub-linear convergence rate lemma (paper Lemma lemma:general, 1910.06378).
   eta_max >= 0 as printed; RHS has d0/(eta_max (R+1)), which blows up when
   eta_max = 0. Real division would make d0/0 = 0 (junk value), so we write
   the eta_max = 0 case explicitly as a disjunct (the bound is vacuous there). -/
def claim_2 : Prop :=
  ∀ (d : ℕ → ℝ), (∀ r, 0 ≤ d r) →
  ∀ (m c c₁ c₂ : ℝ) (R : ℕ), 0 ≤ m → 0 ≤ c → 0 ≤ c₁ → 0 ≤ c₂ →
    m = 0 ∨ (∃ η : ℝ, 0 < η ∧ η ≤ m ∧
      (1 / ((R : ℝ) + 1)) * (∑ r ∈ range (R + 1),
        (d r / η - d (r + 1) / η + c₁ * η + c₂ * η ^ 2)) ≤
      d 0 / (m * (R + 1)) + 2 * Real.sqrt (c₁ * d 0) / Real.sqrt (R + 1) +
      2 * (d 0 / (R + 1)) ^ ((2 : ℝ) / 3) * c₂ ^ ((1 : ℝ) / 3))

/- Counterexample: d identically 0, eta_max=1, R=1, c1=c2=1.
   LHS = eta + eta^2 > 0, RHS = 0, so no positive eta <= 1 works. -/
theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hh := h (fun _ => 0) (fun _ => le_rfl) 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hh
  obtain ⟨t, ht, _, hbad⟩ := hh
  norm_num [sum_range_succ, Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)] at hbad
  nlinarith [sq_nonneg t]

end Audit.A3697
