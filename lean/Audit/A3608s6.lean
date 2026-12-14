import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s6

noncomputable def pOf (n s q : ℕ) : ℝ :=
  ((s : ℝ) - (q : ℝ) / (n : ℝ)) / ((q : ℝ) - (q : ℝ) / (n : ℝ))

noncomputable def RuOf (s q : ℕ) : ℝ :=
  (q : ℝ) * (1 - (s : ℝ) / (q : ℝ))

noncomputable def RcOf (n s q : ℕ) : ℝ :=
  (q : ℝ) / (((n : ℝ) * pOf n s q) ^ 2) *
    ((1 - pOf n s q) ^ (n + 1) + ((n : ℝ) - 1) * pOf n s q * (1 - pOf n s q) -
      (1 - pOf n s q) ^ 2)

def claim_1 : Prop :=
  ∀ (nseq sseq qseq : ℕ → ℕ), ∀ (c : ℝ),
  Filter.Tendsto nseq Filter.atTop Filter.atTop →
  Filter.Tendsto sseq Filter.atTop Filter.atTop →
  Filter.Tendsto qseq Filter.atTop Filter.atTop →
  Filter.Tendsto (fun k => (sseq k : ℝ) / (qseq k : ℝ)) Filter.atTop (nhds c) →
  0 < c →
  Filter.Tendsto (fun k => (nseq k : ℝ) / (qseq k : ℝ)) Filter.atTop (nhds 0) →
  (∀ k, 0 < nseq k ∧ 0 < sseq k ∧ 0 < qseq k ∧
    (qseq k : ℝ) / (nseq k : ℝ) ≤ (sseq k : ℝ) ∧ (sseq k : ℝ) ≤ (qseq k : ℝ)) →
  Filter.Tendsto
    (fun k => RcOf (nseq k) (sseq k) (qseq k) /
      ((qseq k : ℝ) * (1 - (sseq k : ℝ) / (qseq k : ℝ)) *
        ((nseq k : ℝ) * (sseq k : ℝ) / (qseq k : ℝ))⁻¹))
    Filter.atTop (nhds 1) ∧
  (∀ k, (qseq k : ℝ) * (1 - (sseq k : ℝ) / (qseq k : ℝ)) *
        ((nseq k : ℝ) * (sseq k : ℝ) / (qseq k : ℝ))⁻¹ =
      RuOf (sseq k) (qseq k) / ((nseq k : ℝ) * (sseq k : ℝ) / (qseq k : ℝ))) ∧
  Asymptotics.IsBigO Filter.atTop
    (fun k => RuOf (sseq k) (qseq k))
    (fun k => (nseq k : ℝ) * RcOf (nseq k) (sseq k) (qseq k)) ∧
  Asymptotics.IsBigO Filter.atTop
    (fun k => (nseq k : ℝ) * RcOf (nseq k) (sseq k) (qseq k))
    (fun k => RuOf (sseq k) (qseq k))

end Audit.A3608s6
