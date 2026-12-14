import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3722

/-!
Formalisation of arXiv:1803.02731v1:
Yang Liu, Ruihu Li, Qiang Fu, Liangdong Lu, Yi Rao,
Some binary BCH codes with length n = 2^m + 1.
-/

/-! ## Core definitions: q-cyclotomic cosets, coset leaders, BCH codes, and IA 2 -/

/-- The q-cyclotomic coset modulo n containing x, as a subset of {0, ..., n - 1}. -/
def cycCoset (q n x : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun k => (x * q ^ k) % n)

/-- x is a q-cyclotomic coset leader modulo n: x ∈ {0, ..., n - 1} and x is minimal in C_x. -/
def isCosetLeader (q n x : ℕ) : Prop :=
  x < n ∧ ∀ y ∈ cycCoset q n x, x ≤ y

/-- d1 > d2 > d3 > d4 > d5 are the first, second, third, fourth, and fifth largest
    q-cyclotomic coset leaders modulo n, respectively. -/
def isTopFiveCosetLeaders (q n d1 d2 d3 d4 d5 : ℕ) : Prop :=
  isCosetLeader q n d1 ∧ isCosetLeader q n d2 ∧ isCosetLeader q n d3 ∧
  isCosetLeader q n d4 ∧ isCosetLeader q n d5 ∧
  d5 < d4 ∧ d4 < d3 ∧ d3 < d2 ∧ d2 < d1 ∧
  ∀ x : ℕ, isCosetLeader q n x →
    x ≤ d5 ∨ x = d4 ∨ x = d3 ∨ x = d2 ∨ x = d1

/-- Defining set T = C_b ∪ C_{b+1} ∪ ... ∪ C_{b+δ-2} modulo n for a BCH code C(n, q, δ, b). -/
def bchDefiningSet (q n δ b : ℕ) : Finset ℕ :=
  (Finset.range (δ - 1)).biUnion (fun j => cycCoset q n (b + j))

/-- The BCH code C(n, q, δ, b) over a finite field F (of cardinality q), realised inside F^n
    via a primitive n-th root of unity ξ in a finite extension field K of F. -/
def bchCode (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]
    (ξ : K) (q n δ b : ℕ) : Submodule F (Fin n → F) where
  carrier := {c | ∀ i ∈ bchDefiningSet q n δ b,
    ∑ j : Fin n, algebraMap F K (c j) * (ξ ^ i) ^ (j : ℕ) = 0}
  add_mem' {x y} hx hy i hi := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    rw [hx i hi, hy i hi, add_zero]
  zero_mem' i _ := by
    simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
  smul_mem' a {x} hx i hi := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
    rw [hx i hi, mul_zero]

/-- Reversibility of a linear code C ⊆ F^n: (c_0, ..., c_{n-1}) ∈ C implies (c_{n-1}, ..., c_0) ∈ C. -/
def isReversible {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ C, (fun j : Fin n => c ⟨n - 1 - j.1, by omega⟩) ∈ C

/-- Minimum Hamming distance of a linear code C is at least D. -/
def minDistGe {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (D : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y

/-- Minimum Hamming distance of a linear code C equals D. -/
def hasMinDist {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (D : ℕ) : Prop :=
  minDistGe C D ∧ ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = D

/-- Coset leader constants δ_1, ..., δ_5 of Lemma 3.2 for m = 2t + 1, n = 2^m + 1. -/
def s3_d1 (t : ℕ) : ℕ := (2 ^ (2 * t + 1) + 1) / 3
def s3_d2 (t : ℕ) : ℕ := (2 ^ (2 * t + 1) + 1 - 3) / 6
def s3_d3 (t : ℕ) : ℕ := s3_d2 t - 2
def s3_d4 (t : ℕ) : ℕ := s3_d2 t - 8
def s3_d5 (t : ℕ) : ℕ := s3_d2 t - 10

/-- Coset leader constants δ_1, ..., δ_5 of Lemma 4.2 for m = 4t + 2, n = 2^m + 1. -/
def s4_d1 (t : ℕ) : ℕ := (2 ^ (4 * t + 2) + 1) / 5
def s4_d2 (t : ℕ) : ℕ := 2 ^ (4 * t - 1) + (2 ^ (4 * t) - 1) / 5
def s4_d3 (t : ℕ) : ℕ := s4_d2 t - 6
def s4_d4 (t : ℕ) : ℕ := if t = 2 then s4_d2 t - 8 else s4_d2 t - 96
def s4_d5 (t : ℕ) : ℕ := if t = 2 then s4_d2 t - 24 else s4_d2 t - 102

/-- Iterative Algorithm 2 (IA 2): step r = t - 2 produces the list of 2^r intervals J_1, ..., J_{2^r}
    partitioning [1, 3 * 2^{4r + 2}]. -/
def ia2Step : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 12)]
  | r + 1 =>
    let prev := ia2Step r
    let shift := 3 * 2 ^ (4 * r + 2)
    let shifted := prev.dropLast.map (fun p => (p.1 + shift, p.2 + shift))
    let lastStart := (prev.getLast?.map Prod.fst).getD 1
    prev ++ shifted ++ [(lastStart + shift, 3 * 2 ^ (4 * (r + 1) + 2))]

/-- Notation 2 interval shift [a, b] + c = [a + c, b + c]. -/
def shiftInterval (p : ℕ × ℕ) (c : ℕ) : ℕ × ℕ :=
  (p.1 + c, p.2 + c)

/-- Coset leader constants δ_1, ..., δ_5 of Theorem 5.2 for m = 8t + 4, n = 2^m + 1. -/
def s5_d1 (t : ℕ) : ℕ := 3 * (2 ^ (8 * t + 4) + 1) / 17
def s5_d2 (t : ℕ) : ℕ :=
  if t = 1 then s5_d1 t - 6 else s5_d1 t - (s5_d1 t + 45) / 128
def s5_d3 (t : ℕ) : ℕ :=
  if t = 1 then s5_d2 t - 24 else s5_d2 t - 90
def s5_d4 (t : ℕ) : ℕ :=
  if t = 1 then s5_d3 t - 2
  else if t = 2 then s5_d3 t - 6
  else s5_d3 t - 22950
def s5_d5 (t : ℕ) : ℕ :=
  if t = 1 then s5_d4 t - 38
  else if t = 2 then s5_d4 t - 384
  else s5_d4 t - 90

/-! ## Formalised claims -/

/-- Proposition 2.1: Lower bounds on the dimension k of C(n, q, δ, b). -/
def claim_1 : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    (ξ : K) (q n δ b : ℕ),
    Fintype.card F = q → 0 < n → Nat.Coprime q n → IsPrimitiveRoot ξ n → 1 ≤ δ →
    let k : ℤ := (Module.finrank F (bchCode F ξ q n δ b) : ℤ)
    let ord : ℤ := (orderOf (q : ZMod n) : ℤ)
    (k ≥ (n : ℤ) - ord * ((δ : ℤ) - 1)) ∧
    (q = 2 → b = 1 → Odd δ → k ≥ (n : ℤ) - ord * ((δ : ℤ) - 1) / 2)

/-- Proposition 2.2: Dimension formula for narrow-sense BCH codes C(n, q, δ, 1). -/
def claim_2 : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    (ξ : K) (q n m δ : ℕ),
    Fintype.card F = q → 0 < n → Nat.Coprime q n → IsPrimitiveRoot ξ n →
    m = orderOf (q : ZMod n) →
    q ^ (m / 2) ≤ n → n ≤ q ^ m - 1 →
    2 ≤ δ → δ ≤ n →
    (δ : ℚ) ≤ (n : ℚ) * (q : ℚ) ^ ((m + 1) / 2) / ((q : ℚ) ^ m - 1) →
    (Module.finrank F (bchCode F ξ q n δ 1) : ℤ) =
      (n : ℤ) - (m : ℤ) * Int.ceil (((δ : ℚ) - 1) * (1 - 1 / (q : ℚ)))

/-- Lemma 2.3 (Theorem 18 of [Ding7]): Parameters of the reversible BCH code C(n, q, δ, 0)
    of length n = q^l + 1 for 3 ≤ δ ≤ q^{⌊(l-1)/2⌋} + 3. -/
def claim_3 : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    (ξ : K) (q l δ : ℕ),
    Fintype.card F = q → 1 ≤ l → IsPrimitiveRoot ξ (q ^ l + 1) →
    3 ≤ δ → δ ≤ q ^ ((l - 1) / 2) + 3 →
    let C := bchCode F ξ q (q ^ l + 1) δ 0
    isReversible C ∧
    (Module.finrank F C : ℤ) =
      (q : ℤ) ^ l - 2 * (l : ℤ) * ((δ : ℤ) - 2 - ((δ : ℤ) - 2) / (q : ℤ)) ∧
    minDistGe C (2 * (δ - 1))

/-- Lemma 2.4(1) (Theorems 38 and 39 of [Ding8], even m ≥ 4): Parameters of C(q^m+1, q, δ, 1)
    and C(q^m+1, q, δ+1, 0) as printed. -/
def claim_4 : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    (ξ : K) (q m δ : ℕ),
    Fintype.card F = q → 4 ≤ m → Even m →
    IsPrimitiveRoot ξ (q ^ m + 1) →
    2 ≤ δ → δ ≤ q ^ ((m - 1) / 2 + 1) →
    let n := q ^ m + 1
    let C1 := bchCode F ξ q n δ 1
    let C0 := bchCode F ξ q n (δ + 1) 0
    (Module.finrank F C1 : ℤ) =
      (q : ℤ) ^ m + 1 - 2 * (m : ℤ) * ((δ : ℤ) - 1 - ((δ : ℤ) - 1) / (q : ℤ)) ∧
    minDistGe C1 δ ∧
    (Module.finrank F C0 : ℤ) =
      (q : ℤ) ^ m - 2 * (m : ℤ) * ((δ : ℤ) - (δ : ℤ) / (q : ℤ)) ∧
    minDistGe C0 (2 * δ)

/-- Lemma 2.4(2) (Theorems 38 and 39 of [Ding8], odd m ≥ 3): Dimension of C(q^m+1, q, δ, 1)
    as printed. -/
def claim_5 : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    (ξ : K) (q m δ : ℕ),
    Fintype.card F = q → 3 ≤ m → Odd m →
    IsPrimitiveRoot ξ (q ^ m + 1) →
    let h := (m - 1) / 2
    2 ≤ δ → δ ≤ q ^ (h + 1) →
    let k : ℤ := (Module.finrank F (bchCode F ξ q (q ^ m + 1) δ 1) : ℤ)
    (δ ≤ q ^ (h + 1) - q →
      k = (q : ℤ) ^ m + 1 - 2 * (m : ℤ) * ((δ : ℤ) - 1 - ((δ : ℤ) - 1) / (q : ℤ))) ∧
    (q ^ (h + 1) - q + 1 ≤ δ →
      k = (q : ℤ) ^ m + 1 - 2 * (m : ℤ) * ((q : ℤ) ^ (h + 1) - (q : ℤ) - ((δ : ℤ) - 1) / (q : ℤ)))

/-- Theorem 3.1: Coset leader classification for odd x ≤ 2^{t+2} + 7 when m = 2t + 1 ≥ 11. -/
def claim_6 : Prop :=
  ∀ t x : ℕ, 5 ≤ t → Odd x →
    let n := 2 ^ (2 * t + 1) + 1
    (1 ≤ x ∧ x ≤ 2 ^ (t + 1) - 3 → isCosetLeader 2 n x) ∧
    (2 ^ (t + 1) + 3 ≤ x ∧ x ≤ 2 ^ (t + 1) + 2 ^ t - 3 → isCosetLeader 2 n x) ∧
    (2 ^ (t + 1) + 2 ^ t + 3 ≤ x ∧ x ≤ 2 ^ (t + 2) - 9 → isCosetLeader 2 n x) ∧
    ((x = 2 ^ (t + 1) - 1 ∨ x = 2 ^ (t + 1) + 1 ∨
      x = 2 ^ (t + 1) + 2 ^ t - 1 ∨ x = 2 ^ (t + 1) + 2 ^ t + 1 ∨
      (2 ^ (t + 2) - 7 ≤ x ∧ x ≤ 2 ^ (t + 2) + 7)) → ¬ isCosetLeader 2 n x)

/-- Lemma 3.2: δ_1, ..., δ_5 are coset leaders modulo n = 2^{2t+1} + 1 (t ≥ 5). -/
def claim_7 : Prop :=
  ∀ t : ℕ, 5 ≤ t →
    let n := 2 ^ (2 * t + 1) + 1
    isCosetLeader 2 n (s3_d1 t) ∧ isCosetLeader 2 n (s3_d2 t) ∧
    isCosetLeader 2 n (s3_d3 t) ∧ isCosetLeader 2 n (s3_d4 t) ∧
    isCosetLeader 2 n (s3_d5 t)

/-- Lemma 3.3: Odd x ∈ [δ_2 + 2, δ_2 + 2^{2t-4}] is not a coset leader (m = 2t + 1 ≥ 11). -/
def claim_8 : Prop :=
  ∀ t x : ℕ, 5 ≤ t → Odd x →
    s3_d2 t + 2 ≤ x → x ≤ s3_d2 t + 2 ^ (2 * t - 4) →
    ¬ isCosetLeader 2 (2 ^ (2 * t + 1) + 1) x

/-- Lemma 3.4: Odd x > δ_2 with x ≠ δ_1 is not a coset leader (m = 2t + 1 ≥ 11). -/
def claim_9 : Prop :=
  ∀ t x : ℕ, 5 ≤ t → Odd x →
    s3_d2 t < x → x ≠ s3_d1 t →
    ¬ isCosetLeader 2 (2 ^ (2 * t + 1) + 1) x

/-- Theorem 3.5: δ_1, ..., δ_5 are the first five largest coset leaders (m = 2t + 1 ≥ 11). -/
def claim_10 : Prop :=
  ∀ t : ℕ, 5 ≤ t →
    isTopFiveCosetLeaders 2 (2 ^ (2 * t + 1) + 1)
      (s3_d1 t) (s3_d2 t) (s3_d3 t) (s3_d4 t) (s3_d5 t)

/-- Lemma 3.6: Coset size |C_x| = 2m for 1 ≤ x ≤ 2^{t+2} + 7 or x ∈ {δ_2, δ_3, δ_4, δ_5}
    (m = 2t + 1 ≥ 11). -/
def claim_11 : Prop :=
  ∀ t x : ℕ, 5 ≤ t →
    let m := 2 * t + 1
    let n := 2 ^ m + 1
    ((1 ≤ x ∧ x ≤ 2 ^ (t + 2) + 7) ∨
      x = s3_d2 t ∨ x = s3_d3 t ∨ x = s3_d4 t ∨ x = s3_d5 t) →
    (cycCoset 2 n x).card = 2 * m

/-- Theorem 3.7: Parameters of C(n, 2, δ, 1) and C(n, 2, δ+1, 0) for odd δ and m = 2t + 1 ≥ 11. -/
def claim_12 : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    (ξ : K) (t δ : ℕ),
    Fintype.card F = 2 → 5 ≤ t → Odd δ →
    let m := 2 * t + 1
    let n := 2 ^ m + 1
    IsPrimitiveRoot ξ n →
    let C1 := bchCode F ξ 2 n δ 1
    let C0 := bchCode F ξ 2 n (δ + 1) 0
    let k1 : ℤ := (Module.finrank F C1 : ℤ)
    let k0 : ℤ := (Module.finrank F C0 : ℤ)
    let d1 := s3_d1 t
    let d2 := s3_d2 t
    let d3 := s3_d3 t
    let d4 := s3_d4 t
    let d5 := s3_d5 t
    ((2 ^ (t + 1) + 3 ≤ δ ∧ δ ≤ 2 ^ (t + 1) + 2 ^ t - 3 →
        k1 = (n : ℤ) - (m : ℤ) * (δ : ℤ) + 5 * (m : ℤ) ∧ minDistGe C1 δ) ∧
     (2 ^ (t + 1) + 2 ^ t + 3 ≤ δ ∧ δ ≤ 2 ^ (t + 2) - 9 →
        k1 = (n : ℤ) - (m : ℤ) * (δ : ℤ) + 9 * (m : ℤ) ∧ minDistGe C1 δ) ∧
     (2 ^ (t + 2) - 7 ≤ δ ∧ δ ≤ 2 ^ (t + 2) + 9 →
        k1 = (n : ℤ) - (2 : ℤ) ^ (t + 2) * (m : ℤ) + 16 * (m : ℤ) ∧
        minDistGe C1 (2 ^ (t + 2) + 9)) ∧
     (d2 + 2 ≤ δ ∧ δ ≤ d1 → k1 = 3 ∧ minDistGe C1 d1) ∧
     (d3 + 2 ≤ δ ∧ δ ≤ d2 → k1 = 2 * (m : ℤ) + 3 ∧ minDistGe C1 d2) ∧
     (d4 + 2 ≤ δ ∧ δ ≤ d3 → k1 = 4 * (m : ℤ) + 3 ∧ minDistGe C1 d3) ∧
     (d5 + 2 ≤ δ ∧ δ ≤ d4 → k1 = 6 * (m : ℤ) + 3 ∧ minDistGe C1 d4) ∧
     (d1 + 2 ≤ δ ∧ δ ≤ n → k1 = 1 ∧ hasMinDist C1 n)) ∧
    ((2 ^ (t + 1) + 3 ≤ δ ∧ δ ≤ 2 ^ (t + 1) + 2 ^ t - 3 →
        k0 = (2 : ℤ) ^ m - (m : ℤ) * (δ : ℤ) + 5 * (m : ℤ) ∧ minDistGe C0 (2 * δ)) ∧
     (2 ^ (t + 1) + 2 ^ t + 3 ≤ δ ∧ δ ≤ 2 ^ (t + 2) - 9 →
        k0 = (2 : ℤ) ^ m - (m : ℤ) * (δ : ℤ) + 9 * (m : ℤ) ∧ minDistGe C0 (2 * δ)) ∧
     (2 ^ (t + 2) - 7 ≤ δ ∧ δ ≤ 2 ^ (t + 2) + 9 →
        k0 = (2 : ℤ) ^ m - (2 : ℤ) ^ (t + 2) * (m : ℤ) + 16 * (m : ℤ) ∧
        minDistGe C0 (2 * (2 ^ (t + 2) + 9))) ∧
     (d2 + 2 ≤ δ ∧ δ ≤ d1 → k0 = 2 ∧ minDistGe C0 (2 * d1)) ∧
     (d3 + 2 ≤ δ ∧ δ ≤ d2 → k0 = 2 * (m : ℤ) + 2 ∧ minDistGe C0 (2 * d2)) ∧
     (d4 + 2 ≤ δ ∧ δ ≤ d3 → k0 = 4 * (m : ℤ) + 2 ∧ minDistGe C0 (2 * d3)) ∧
     (d5 + 2 ≤ δ ∧ δ ≤ d4 → k0 = 6 * (m : ℤ) + 2 ∧ minDistGe C0 (2 * d4)))

/-- Theorem 4.1: Coset leader classification for odd x ≤ 2^{2t+2} + 2^{2t+1} + 3
    when m = 4t + 2 ≥ 10. -/
def claim_13 : Prop :=
  ∀ t x : ℕ, 2 ≤ t → Odd x →
    let n := 2 ^ (4 * t + 2) + 1
    (1 ≤ x ∧ x ≤ 2 ^ (2 * t + 1) - 1 → isCosetLeader 2 n x) ∧
    (2 ^ (2 * t + 1) + 3 ≤ x ∧ x ≤ 2 ^ (2 * t + 2) - 5 → isCosetLeader 2 n x) ∧
    (2 ^ (2 * t + 2) + 5 ≤ x ∧ x ≤ 2 ^ (2 * t + 2) + 2 ^ (2 * t) - 3 → isCosetLeader 2 n x) ∧
    (2 ^ (2 * t + 2) + 2 ^ (2 * t) + 3 ≤ x ∧ x ≤ 2 ^ (2 * t + 2) + 2 ^ (2 * t + 1) - 3 →
      isCosetLeader 2 n x) ∧
    ((x = 2 ^ (2 * t + 1) + 1 ∨
      (2 ^ (2 * t + 2) - 3 ≤ x ∧ x ≤ 2 ^ (2 * t + 2) + 3) ∨
      (2 ^ (2 * t + 2) + 2 ^ (2 * t) - 1 ≤ x ∧ x ≤ 2 ^ (2 * t + 2) + 2 ^ (2 * t) + 1) ∨
      (2 ^ (2 * t + 2) + 2 ^ (2 * t + 1) - 1 ≤ x ∧ x ≤ 2 ^ (2 * t + 2) + 2 ^ (2 * t + 1) + 3)) →
      ¬ isCosetLeader 2 n x)

/-- Lemma 4.2: δ_1, ..., δ_5 are coset leaders modulo n = 2^{4t+2} + 1 (t ≥ 2). -/
def claim_14 : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    let n := 2 ^ (4 * t + 2) + 1
    isCosetLeader 2 n (s4_d1 t) ∧ isCosetLeader 2 n (s4_d2 t) ∧
    isCosetLeader 2 n (s4_d3 t) ∧ isCosetLeader 2 n (s4_d4 t) ∧
    isCosetLeader 2 n (s4_d5 t)

/-- Example 2: Formulas for J_8, J_{10}, J_{15} at t = 8 in IA 2 as printed. -/
def claim_15 : Prop :=
  let J (s : ℕ) := (ia2Step 6).getD (s - 1) (0, 0)
  J 8 = shiftInterval (J (2 ^ 3)) (2 ^ 18 * 0) ∧
  J 10 = shiftInterval (J (2 ^ 1)) (2 ^ 14) ∧
  J 10 = shiftInterval (J (2 ^ 1)) (2 ^ 10 * 2 ^ 4) ∧
  J 15 = shiftInterval (J (2 ^ 0)) (2 ^ 6 + 2 ^ 10 + 2 ^ 14) ∧
  J 15 = shiftInterval (J (2 ^ 0)) (2 ^ 6 * 273)

/-- Lemma 4.3: Odd x ∈ [δ_2 + 2, δ_2 + 3 * 2^{4t-5}] is not a coset leader (m = 4t + 2 ≥ 10). -/
def claim_16 : Prop :=
  ∀ t x : ℕ, 2 ≤ t → Odd x →
    s4_d2 t + 2 ≤ x → x ≤ s4_d2 t + 3 * 2 ^ (4 * t - 5) →
    ¬ isCosetLeader 2 (2 ^ (4 * t + 2) + 1) x

/-- Lemma 4.4: Odd x > δ_2 with x ≠ δ_1 is not a coset leader (m = 4t + 2 ≥ 10). -/
def claim_17 : Prop :=
  ∀ t x : ℕ, 2 ≤ t → Odd x →
    s4_d2 t < x → x ≠ s4_d1 t →
    ¬ isCosetLeader 2 (2 ^ (4 * t + 2) + 1) x

/-- Theorem 4.5: δ_1, ..., δ_5 are the first five largest coset leaders (m = 4t + 2 ≥ 10). -/
def claim_18 : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    isTopFiveCosetLeaders 2 (2 ^ (4 * t + 2) + 1)
      (s4_d1 t) (s4_d2 t) (s4_d3 t) (s4_d4 t) (s4_d5 t)

/-- Lemma 4.6: Coset size |C_x| = 2m for 1 ≤ x ≤ 2^{2t+2} + 2^{2t+1} + 3 or
    x ∈ {δ_2, δ_3, δ_4, δ_5} (m = 4t + 2 ≥ 10). -/
def claim_19 : Prop :=
  ∀ t x : ℕ, 2 ≤ t →
    let m := 4 * t + 2
    let n := 2 ^ m + 1
    ((1 ≤ x ∧ x ≤ 2 ^ (2 * t + 2) + 2 ^ (2 * t + 1) + 3) ∨
      x = s4_d2 t ∨ x = s4_d3 t ∨ x = s4_d4 t ∨ x = s4_d5 t) →
    (cycCoset 2 n x).card = 2 * m

/-- Theorem 4.7: Parameters of C(n, 2, δ, 1) and C(n, 2, δ+1, 0) for odd δ and m = 4t + 2 ≥ 10,
    with the printed range δ_i + 2 ≤ δ ≤ δ_i in the last branch of part (2). -/
def claim_20 : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    (ξ : K) (t δ : ℕ),
    Fintype.card F = 2 → 2 ≤ t → Odd δ →
    let m := 4 * t + 2
    let n := 2 ^ m + 1
    let a := 2 ^ (2 * t + 2) + 2 ^ (2 * t + 1)
    IsPrimitiveRoot ξ n →
    let C1 := bchCode F ξ 2 n δ 1
    let C0 := bchCode F ξ 2 n (δ + 1) 0
    let k1 : ℤ := (Module.finrank F C1 : ℤ)
    let k0 : ℤ := (Module.finrank F C0 : ℤ)
    let d1 := s4_d1 t
    let d2 := s4_d2 t
    let d3 := s4_d3 t
    let d4 := s4_d4 t
    let d5 := s4_d5 t
    ((2 ^ (2 * t + 1) + 3 ≤ δ ∧ δ ≤ 2 ^ (2 * t + 2) - 5 →
        k1 = (n : ℤ) - (m : ℤ) * (δ : ℤ) + 3 * (m : ℤ) ∧ minDistGe C1 δ) ∧
     (2 ^ (2 * t + 2) + 5 ≤ δ ∧ δ ≤ 2 ^ (2 * t + 2) + 2 ^ (2 * t) - 3 →
        k1 = (n : ℤ) - (m : ℤ) * (δ : ℤ) + 11 * (m : ℤ) ∧ minDistGe C1 δ) ∧
     (2 ^ (2 * t + 2) + 2 ^ (2 * t) + 3 ≤ δ ∧ δ ≤ a - 3 →
        k1 = (n : ℤ) - (m : ℤ) * (δ : ℤ) + 15 * (m : ℤ) ∧ minDistGe C1 δ) ∧
     (a - 1 ≤ δ ∧ δ ≤ a + 5 →
        k1 = (n : ℤ) - (m : ℤ) * (a : ℤ) + 16 * (m : ℤ) ∧ minDistGe C1 (a + 5)) ∧
     (d2 + 2 ≤ δ ∧ δ ≤ d1 → k1 = 5 ∧ minDistGe C1 d1) ∧
     (d3 + 2 ≤ δ ∧ δ ≤ d2 → k1 = 2 * (m : ℤ) + 5 ∧ minDistGe C1 d2) ∧
     (d4 + 2 ≤ δ ∧ δ ≤ d3 → k1 = 4 * (m : ℤ) + 5 ∧ minDistGe C1 d3) ∧
     (d5 + 2 ≤ δ ∧ δ ≤ d4 → k1 = 6 * (m : ℤ) + 5 ∧ minDistGe C1 d4) ∧
     (d1 + 2 ≤ δ ∧ δ ≤ n → k1 = 1 ∧ hasMinDist C1 n)) ∧
    ((2 ^ (2 * t + 1) + 3 ≤ δ ∧ δ ≤ 2 ^ (2 * t + 2) - 5 →
        k0 = (2 : ℤ) ^ m - (m : ℤ) * (δ : ℤ) + 3 * (m : ℤ) ∧ minDistGe C0 (2 * δ)) ∧
     (2 ^ (2 * t + 2) + 5 ≤ δ ∧ δ ≤ 2 ^ (2 * t + 2) + 2 ^ (2 * t) - 3 →
        k0 = (2 : ℤ) ^ m - (m : ℤ) * (δ : ℤ) + 11 * (m : ℤ) ∧ minDistGe C0 (2 * δ)) ∧
     (2 ^ (2 * t + 2) + 2 ^ (2 * t) + 3 ≤ δ ∧ δ ≤ a - 3 →
        k0 = (2 : ℤ) ^ m - (m : ℤ) * (δ : ℤ) + 15 * (m : ℤ) ∧ minDistGe C0 (2 * δ)) ∧
     (a - 1 ≤ δ ∧ δ ≤ a + 5 →
        k0 = (2 : ℤ) ^ m - (m : ℤ) * (a : ℤ) + 16 * (m : ℤ) ∧ minDistGe C0 (2 * (a + 5))) ∧
     (d1 + 2 ≤ δ ∧ δ ≤ d1 → k0 = 4 ∧ minDistGe C0 (2 * d1)) ∧
     (d2 + 2 ≤ δ ∧ δ ≤ d2 → k0 = 2 * (m : ℤ) + 4 ∧ minDistGe C0 (2 * d2)) ∧
     (d3 + 2 ≤ δ ∧ δ ≤ d3 → k0 = 4 * (m : ℤ) + 4 ∧ minDistGe C0 (2 * d3)) ∧
     (d4 + 2 ≤ δ ∧ δ ≤ d4 → k0 = 6 * (m : ℤ) + 4 ∧ minDistGe C0 (2 * d4)))

/-- Theorem 5.1: Coset leader classification for odd x ≤ 2^{4t+3} + 2^{4t+2} + 2^{4t+1} + 1
    when m = 8t + 4 ≥ 12. -/
def claim_21 : Prop :=
  ∀ t x : ℕ, 1 ≤ t → Odd x →
    let n := 2 ^ (8 * t + 4) + 1
    (1 ≤ x ∧ x ≤ 2 ^ (4 * t + 2) - 1 → isCosetLeader 2 n x) ∧
    (2 ^ (4 * t + 2) + 3 ≤ x ∧ x ≤ 2 ^ (4 * t + 3) - 5 → isCosetLeader 2 n x) ∧
    (2 ^ (4 * t + 3) + 5 ≤ x ∧ x ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 1) - 3 →
      isCosetLeader 2 n x) ∧
    (2 ^ (4 * t + 3) + 2 ^ (4 * t + 1) + 3 ≤ x ∧ x ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) - 3 →
      isCosetLeader 2 n x) ∧
    (2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 5 ≤ x ∧
      x ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 2 ^ (4 * t + 1) - 3 → isCosetLeader 2 n x) ∧
    ((x = 2 ^ (4 * t + 2) + 1 ∨
      (2 ^ (4 * t + 3) - 3 ≤ x ∧ x ≤ 2 ^ (4 * t + 3) + 3) ∨
      (2 ^ (4 * t + 3) + 2 ^ (4 * t + 1) - 1 ≤ x ∧ x ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 1) + 1) ∨
      (2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) - 1 ≤ x ∧ x ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 3) ∨
      (2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 2 ^ (4 * t + 1) - 1 ≤ x ∧
        x ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 2 ^ (4 * t + 1) + 1)) →
      ¬ isCosetLeader 2 n x)

/-- Theorem 5.2: δ_1, ..., δ_5 are the first five largest coset leaders (m = 8t + 4 ≥ 12). -/
def claim_22 : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    isTopFiveCosetLeaders 2 (2 ^ (8 * t + 4) + 1)
      (s5_d1 t) (s5_d2 t) (s5_d3 t) (s5_d4 t) (s5_d5 t)

/-- Lemma 5.3: Coset sizes |C_x| = 2m and |C_{δ_1}| = 8 for m = 8t + 4 ≥ 12. -/
def claim_23 : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    let m := 8 * t + 4
    let n := 2 ^ m + 1
    (cycCoset 2 n (s5_d1 t)).card = 8 ∧
    ∀ x : ℕ,
      ((1 ≤ x ∧ x ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 2 ^ (4 * t + 1) + 1) ∨
        x = s5_d2 t ∨ x = s5_d3 t ∨ x = s5_d4 t ∨ x = s5_d5 t) →
      (cycCoset 2 n x).card = 2 * m

/-- Theorem 5.4: Parameters of C(n, 2, δ, 1) and C(n, 2, δ+1, 0) for odd δ and m = 8t + 4 ≥ 12. -/
def claim_24 : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    (ξ : K) (t δ : ℕ),
    Fintype.card F = 2 → 1 ≤ t → Odd δ →
    let m := 8 * t + 4
    let n := 2 ^ m + 1
    let b := 2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 2 ^ (4 * t + 1)
    IsPrimitiveRoot ξ n →
    let C1 := bchCode F ξ 2 n δ 1
    let C0 := bchCode F ξ 2 n (δ + 1) 0
    let k1 : ℤ := (Module.finrank F C1 : ℤ)
    let k0 : ℤ := (Module.finrank F C0 : ℤ)
    let d1 := s5_d1 t
    let d2 := s5_d2 t
    let d3 := s5_d3 t
    let d4 := s5_d4 t
    let d5 := s5_d5 t
    ((2 ^ (4 * t + 2) + 3 ≤ δ ∧ δ ≤ 2 ^ (4 * t + 3) - 5 →
        k1 = (n : ℤ) - (m : ℤ) * (δ : ℤ) + 3 * (m : ℤ) ∧ minDistGe C1 δ) ∧
     (2 ^ (4 * t + 3) + 5 ≤ δ ∧ δ ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 1) - 3 →
        k1 = (n : ℤ) - (m : ℤ) * (δ : ℤ) + 11 * (m : ℤ) ∧ minDistGe C1 δ) ∧
     (2 ^ (4 * t + 3) + 2 ^ (4 * t + 1) + 3 ≤ δ ∧ δ ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) - 3 →
        k1 = (n : ℤ) - (m : ℤ) * (δ : ℤ) + 15 * (m : ℤ) ∧ minDistGe C1 δ) ∧
     (2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 5 ≤ δ ∧ δ ≤ b - 3 →
        k1 = (n : ℤ) - (m : ℤ) * (δ : ℤ) + 21 * (m : ℤ) ∧ minDistGe C1 δ) ∧
     (b - 1 ≤ δ ∧ δ ≤ b + 3 →
        k1 = (n : ℤ) - (m : ℤ) * (b : ℤ) + 22 * (m : ℤ) ∧ minDistGe C1 (b + 3)) ∧
     (d2 + 2 ≤ δ ∧ δ ≤ d1 → k1 = 9 ∧ minDistGe C1 d1) ∧
     (d3 + 2 ≤ δ ∧ δ ≤ d2 → k1 = 2 * (m : ℤ) + 9 ∧ minDistGe C1 d2) ∧
     (d4 + 2 ≤ δ ∧ δ ≤ d3 → k1 = 4 * (m : ℤ) + 9 ∧ minDistGe C1 d3) ∧
     (d5 + 2 ≤ δ ∧ δ ≤ d4 → k1 = 6 * (m : ℤ) + 9 ∧ minDistGe C1 d4) ∧
     (d1 + 2 ≤ δ ∧ δ ≤ n → k1 = 1 ∧ hasMinDist C1 n)) ∧
    ((2 ^ (4 * t + 2) + 3 ≤ δ ∧ δ ≤ 2 ^ (4 * t + 3) - 5 →
        k0 = (2 : ℤ) ^ m - (m : ℤ) * (δ : ℤ) + 3 * (m : ℤ) ∧ minDistGe C0 (2 * δ)) ∧
     (2 ^ (4 * t + 3) + 5 ≤ δ ∧ δ ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 1) - 5 →
        k0 = (2 : ℤ) ^ m - (m : ℤ) * (δ : ℤ) + 11 * (m : ℤ) ∧ minDistGe C0 (2 * δ)) ∧
     (2 ^ (4 * t + 3) + 2 ^ (4 * t + 1) + 3 ≤ δ ∧ δ ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) - 3 →
        k0 = (2 : ℤ) ^ m - (m : ℤ) * (δ : ℤ) + 15 * (m : ℤ) ∧ minDistGe C0 (2 * δ)) ∧
     (2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 5 ≤ δ ∧ δ ≤ b - 3 →
        k0 = (2 : ℤ) ^ m - (m : ℤ) * (δ : ℤ) + 21 * (m : ℤ) ∧ minDistGe C0 (2 * δ)) ∧
     (b - 1 ≤ δ ∧ δ ≤ b + 3 →
        k0 = (2 : ℤ) ^ m - (m : ℤ) * (b : ℤ) + 22 * (m : ℤ) ∧ minDistGe C0 (2 * (b + 3))) ∧
     (d2 + 2 ≤ δ ∧ δ ≤ d1 → k0 = 8 ∧ minDistGe C0 (2 * d1)) ∧
     (d3 + 2 ≤ δ ∧ δ ≤ d2 → k0 = 2 * (m : ℤ) + 8 ∧ minDistGe C0 (2 * d2)) ∧
     (d4 + 2 ≤ δ ∧ δ ≤ d3 → k0 = 4 * (m : ℤ) + 8 ∧ minDistGe C0 (2 * d3)) ∧
     (d5 + 2 ≤ δ ∧ δ ≤ d4 → k0 = 6 * (m : ℤ) + 8 ∧ minDistGe C0 (2 * d4)))

/-- Lemma 0.1 (Appendix): Monotonicity of f(k) = 2^{-k} a + 2^k b for k ≥ (log_2 a - log_2 b) / 2. -/
def claim_25 : Prop :=
  ∀ a b k1 k2 : ℝ, 0 < a → 0 < b → 0 < k1 → 0 < k2 →
    (Real.logb 2 a - Real.logb 2 b) / 2 ≤ k1 → k1 ≤ k2 →
    (2 : ℝ) ^ (-k1) * a + (2 : ℝ) ^ k1 * b ≤ (2 : ℝ) ^ (-k2) * a + (2 : ℝ) ^ k2 * b

end Audit.A3722
