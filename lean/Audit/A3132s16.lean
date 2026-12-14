import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s16

noncomputable def symP (n : ℕ) (p : Nat.Partition n) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, i ^ (p.parts.count i) * Nat.factorial (p.parts.count i)

noncomputable def zTwoP (n : ℕ) (p : Nat.Partition n) : ℕ :=
  (Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => (γ ^ 2).cycleType = p.parts)).card

noncomputable def deltaS (n : ℕ) (g : Equiv.Perm (Fin n)) : ℚ :=
  if g = 1 then 1 else 0

noncomputable def sThreeTwoOne (n : ℕ) : ℚ :=
  ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
    deltaS n (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹)

def claim_1 : Prop :=
  ∀ n : ℕ, sThreeTwoOne n
    = (1 / (Nat.factorial n : ℚ)) *
      ∑ p : Nat.Partition n, (zTwoP n p : ℚ) * (symP n p : ℚ)

end Audit.A3132s16
