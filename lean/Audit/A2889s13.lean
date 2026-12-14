import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2889s13

def weight {n : ℕ} {K : Type} [Field K] [DecidableEq K] (c : Fin n → K) : ℕ :=
  (Finset.univ.filter fun i => c i ≠ 0).card

noncomputable def minDist {n : ℕ} {K : Type} [Field K] [DecidableEq K]
    (C : Submodule K (Fin n → K)) : ℕ :=
  sInf {d | ∃ c ∈ C, c ≠ 0 ∧ weight c = d}

def hermAdj {m n : ℕ} {K : Type} [Field K]
    (A : Matrix (Fin m) (Fin n) K) (q : ℕ) : Matrix (Fin n) (Fin m) K :=
  fun i j => (A j i) ^ q

def Hmat (n k : ℕ) {K : Type} [Field K] (β v : ℕ → K) :
    Matrix (Fin (n - k)) (Fin n) K :=
  fun i j => β j.val * (v j.val) ^ i.val

def Hprime (n k : ℕ) {K : Type} [Field K] (β v : ℕ → K) (α : K) :
    Matrix (Fin (n - k + 1)) (Fin (n + 1)) K :=
  fun i j =>
    if j.val = 0 then
      if i.val = n - k then α else 0
    else if i.val = n - k then
      β (j.val - 1) * (v (j.val - 1)) ^ (n - k)
    else
      β (j.val - 1) * (v (j.val - 1)) ^ i.val

def IsMDSEAQECC (q n a b c : ℕ) : Prop :=
  ∃ len logQ dist ent base : ℕ,
    len = n ∧ logQ = a ∧ dist = b ∧ ent = c ∧ base = q ∧ 0 < len

def claim_1 : Prop :=
  ∀ (q n k : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    (∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ p ^ e = q) →
    2 < q →
    Fintype.card K = q ^ 2 →
    1 ≤ n →
    n ≤ q ^ 2 →
    ∀ C : Submodule K (Fin n → K),
      Module.finrank K C = k →
      minDist C = n - k + 1 →
      (∀ y : Fin n → K,
        (∀ w : Fin n → K, w ∈ C → ∑ i : Fin n, y i * (w i) ^ q = 0) → y ∈ C) →
      ∃ β v : ℕ → K,
        (∀ i : Fin n, β i.val ≠ 0) →
        (∀ i j : Fin n, v i.val = v j.val → i = j) →
        (∀ y : Fin n → K,
          (∀ w : Fin n → K, w ∈ C → ∑ i : Fin n, y i * (w i) ^ q = 0) ↔
            y ∈ Submodule.span K
              (Set.range fun i : Fin (n - k) => Hmat n k β v i)) →
        ∀ α : K, α ≠ 0 →
          α ^ (q + 1) ≠
            -∑ j : Fin n,
              (β j.val * (v j.val) ^ (n - k)) *
                ((β j.val * (v j.val) ^ (n - k)) ^ q) →
          (∃ C' : Submodule K (Fin (n + 1) → K),
            Module.finrank K C' = k ∧
            minDist C' = n - k + 2 ∧
            LinearMap.ker (Matrix.mulVecLin (Hprime n k β v α)) = C' ∧
            Matrix.rank (Hprime n k β v α * hermAdj (Hprime n k β v α) q) = 1) ∧
          IsMDSEAQECC q (n + 1) (2 * k - n) (n - k + 2) 1 ∧
          IsMDSEAQECC q (n + 1) 1 (k + 1) (2 * k - n - 1)

end Audit.A2889s13
