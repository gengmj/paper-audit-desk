import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s36

def claim_1 : Prop :=
  ∀ (n m : ℕ)
    (k : ℝ)
    (hk : k > 0)
    (c c_b : ℕ)
    (eigG : Fin n → ℝ)
    (heigG_negk : ∀ i : Fin n, i.val < c_b → eigG i = -k)
    (heigG_mid : ∀ i : Fin n, c_b ≤ i.val ∧ i.val < n - c → -k < eigG i ∧ eigG i < k)
    (heigG_posk : ∀ i : Fin n, n - c ≤ i.val → eigG i = k)
    (eigLineNeg : Multiset ℝ)
    (lapEigLineNeg : Multiset ℝ)
    (energyLineNeg lapEnergyLineNeg : ℝ)
    (eigLineUnsigned : Multiset ℝ)
    (lapEigLineUnsigned : Multiset ℝ)
    (energyLineUnsigned lapEnergyLineUnsigned signlessLapEnergyLineUnsigned : ℝ),
    eigLineNeg.count (-(2 * k - 2)) = c ∧
    eigLineNeg.count 2 = m - n + c_b ∧
    (∀ i : Fin n, c_b ≤ i.val ∧ i.val < n - c →
      -(2 * k - 2) < 2 - k - eigG i ∧ 2 - k - eigG i < 2) ∧
    lapEigLineNeg.count (4 * k - 4) = c ∧
    lapEigLineNeg.count (2 * k - 4) = m - n + c_b ∧
    (∀ i : Fin n, c ≤ i.val ∧ i.val < n - c_b →
      4 * k - 4 > 3 * k - 4 + eigG i ∧ 3 * k - 4 + eigG i > 2 * k - 4) ∧
    energyLineNeg = (∑ i : Fin (n - c_b), |eigG ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n c_b)⟩ + k - 2|) + 2 * (m - n + c_b : ℝ) ∧
    lapEnergyLineNeg = energyLineNeg ∧
    eigLineUnsigned.count (2 * k - 2) = c ∧
    eigLineUnsigned.count (-2) = m - n + c_b ∧
    (∀ i : Fin n, c_b ≤ i.val ∧ i.val < n - c →
      2 * k - 2 > k - 2 + eigG i ∧ k - 2 + eigG i > -2) ∧
    lapEigLineUnsigned.count 0 = c ∧
    lapEigLineUnsigned.count (2 * k) = m - n + c_b ∧
    (∀ i : Fin n, c ≤ i.val ∧ i.val < n - c_b →
      0 < k - eigG i ∧ k - eigG i < 2 * k) ∧
    energyLineUnsigned = energyLineNeg ∧
    lapEnergyLineUnsigned = energyLineNeg ∧
    signlessLapEnergyLineUnsigned = energyLineNeg

end Audit.A3636s36
