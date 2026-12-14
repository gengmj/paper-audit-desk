import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s1

def quadFormVal {s : ℕ} {K : Type*} [Field K] [Fintype K]
    (A : Matrix (Fin s) (Fin s) K) (v : Fin s → K) : K :=
  ∑ i, ∑ j, v i * A i j * v j

noncomputable def quadChar {K : Type*} [Field K] (a : K) : ℂ :=
  @ite ℂ (∃ b : K, b * b = a) (Classical.propDecidable _) 1 (-1)

noncomputable def qpowHalf (q s r : ℕ) : ℂ :=
  (((q : ℝ) ^ ((s : ℝ) - (r : ℝ) / 2) : ℝ) : ℂ)

def claim_1 : Prop :=
  ∀ (p m k s e : ℕ) [Fact p.Prime],
    0 < m →
    0 < k →
    e = Nat.gcd m k →
    s = m / e →
    Odd s →
    3 ≤ s →
    Nat.Prime p →
    Odd p →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
      Nat.card K = p ^ e →
      ∀ (A : Matrix (Fin s) (Fin s) K) (r : ℕ) (Δ : K) (ζ : ℂ),
        (∀ i j, A i j = A j i) →
        r ≤ s →
        Nat.card {v : Fin s → K // ∀ z, quadFormVal A (v + z) - quadFormVal A v - quadFormVal A z = 0} = (p ^ e) ^ (s - r) →
        (∃ (T Tinv : Matrix (Fin s) (Fin s) K) (d : Fin s → K),
          T * Tinv = 1 ∧
          Tinv * T = 1 ∧
          (∀ i, i.val < r → d i ≠ 0) ∧
          Δ = ∏ i ∈ Finset.univ.filter (fun i => i.val < r), d i ∧
          ∀ v, quadFormVal A v = ∑ i ∈ Finset.univ.filter (fun i => i.val < r), d i * (∑ j, T i j * v j) ^ 2) →
        IsPrimitiveRoot ζ p →
        (((p ^ e) % 4 = 1 →
          (∑ v : Fin s → K, ζ ^ (Algebra.trace (ZMod p) K (quadFormVal A v)).val) =
            quadChar Δ * qpowHalf (p ^ e) s r) ∧
        ((p ^ e) % 4 = 3 →
          (∑ v : Fin s → K, ζ ^ (Algebra.trace (ZMod p) K (quadFormVal A v)).val) =
            quadChar Δ * Complex.I ^ r * qpowHalf (p ^ e) s r))

end Audit.A3473s1
