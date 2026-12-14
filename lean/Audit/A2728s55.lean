import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2728s55

noncomputable def gammaC : ℝ := 0.5772156649015328606

noncomputable def prodBelowNat (x : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range x).filter Nat.Prime, (1 - (1 : ℝ) / p)

noncomputable def prodLeNat (q : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (q + 1)).filter Nat.Prime, (1 - (1 : ℝ) / p)

noncomputable def muNat (x : ℕ) : ℝ :=
  Real.exp gammaC * Real.log x * prodBelowNat x

noncomputable def muReal (x : ℝ) : ℝ :=
  Real.exp gammaC * Real.log x *
    ∏ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 - (1 : ℝ) / p)

noncomputable def mOf (q : ℕ) : ℝ :=
  ⨅ p : {p // p.Prime ∧ q ≤ p}, muNat p.val

noncomputable def MOf (x : ℝ) : ℝ :=
  ⨆ y : {y // x ≤ y}, muReal y.val

noncomputable def dLp (p : ℕ) : ℝ :=
  (1 : ℝ) / p * prodBelowNat p

noncomputable def fPrime (p : ℕ) : ℝ :=
  (1 : ℝ) / ((p : ℝ) * Real.log p)

noncomputable def Mval : ℝ := MOf (2 * 10 ^ 9)

noncomputable def bTermMp (p : ℕ) : ℝ :=
  (Real.pi / 4) * (MOf p / mOf p ^ 2) * Real.exp gammaC * dLp p

noncomputable def bVal (p : ℕ) : ℝ :=
  bTermMp p / fPrime p

noncomputable def C2val : ℝ :=
  ∑' q : {p // p.Prime ∧ 23 < p}, bVal q.val * fPrime q.val

noncomputable def bTermM (p : ℕ) : ℝ :=
  (Real.pi / 4) * (Mval / mOf p ^ 2) * Real.exp gammaC * dLp p

noncomputable def C1val : ℝ :=
  ∑ p ∈ (Finset.range 24).filter (fun p => p.Prime ∧ 2 < p), bTermM p

noncomputable def Sval : ℝ :=
  ∑ p ∈ (Finset.range 24).filter (fun p => p.Prime ∧ 2 < p),
    (1 / mOf p ^ 2) * dLp p

noncomputable def fSet (A : Set ℕ) : ℝ :=
  ∑' a : A, (1 : ℝ) / ((a.val : ℝ) * Real.log a.val)

def primitiveSet (A : Set ℕ) : Prop :=
  (∀ a ∈ A, 1 < a) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b

def claim_1 : Prop :=
  Mval = 1.001 ∧
  (∀ p : ℕ, p.Prime → muNat p * fPrime p = Real.exp gammaC * dLp p) ∧
  C2val = ∑' q : {p // p.Prime ∧ 23 < p}, bTermMp q.val ∧
  C2val ≤ (Real.pi / 4) * (Mval * Real.exp gammaC / muNat 23 ^ 2) * prodLeNat 23 ∧
  (Real.pi / 4) * (Mval * Real.exp gammaC / muNat 23 ^ 2) * prodLeNat 23 = 0.251135 ∧
  (∑' q : {p // p.Prime ∧ 23 < p}, dLp q.val) = prodLeNat 23 ∧
  C1val =
    ∑ p ∈ (Finset.range 24).filter (fun p => p.Prime ∧ 2 < p), bTermM p ∧
  C1val = (Real.pi / 4) * Mval * Real.exp gammaC * 0.39012 ∧
  C1val = 0.5463 ∧
  Sval =
    (1 / muNat 7 ^ 2) *
        (∑ p ∈ (Finset.range 8).filter (fun p => p.Prime ∧ 2 < p ∧ p ≤ 7), dLp p) +
      (1 / muNat 19 ^ 2) *
        (∑ p ∈ (Finset.range 20).filter (fun p => p.Prime ∧ 7 < p ∧ p ≤ 19), dLp p) +
      (1 / muNat 23 ^ 2) * dLp 23 ∧
  Sval = 0.390126 ∧
  (∀ q q' : ℕ,
    (∑ p ∈ (Finset.range (q' + 1)).filter (fun p => p.Prime ∧ q < p ∧ p ≤ q'), dLp p) =
      prodLeNat q - prodLeNat q') ∧
  2 * C1val > 0.722 ∧
  (0.722 : ℝ) > 1 / Real.log 4 ∧
  ∀ (A : Set ℕ) (K : ℕ),
    primitiveSet A →
    2 ∉ A →
    1 ≤ K →
    fSet A ≤ fPrime (2 ^ K) + (2 - (2 : ℝ) ^ (1 - (K : ℝ))) * C1val + 2 * C2val ∧
    fPrime (2 ^ K) + (2 - (2 : ℝ) ^ (1 - (K : ℝ))) * C1val + 2 * C2val ≤
      (2 : ℝ) ^ (-(K : ℝ)) * (1 / Real.log 4 - 2 * C1val) + 2 * (C1val + C2val) ∧
    (2 : ℝ) ^ (-(K : ℝ)) * (1 / Real.log 4 - 2 * C1val) + 2 * (C1val + C2val) ≤
      2 * (C1val + C2val) ∧
    2 * (C1val + C2val) ≤ 1.595

end Audit.A2728s55
