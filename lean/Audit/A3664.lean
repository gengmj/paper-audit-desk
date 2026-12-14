import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3664

open Int

/-- Lemma 5.1: scaling a solution whose coordinates are twelve mod twenty. -/
def claim_1 : Prop :=
  ∀ n : ℕ, ∀ x1 x2 x3 x4 : ℤ,
    x1 ^ 2 + 2 * x2 ^ 2 + 4 * x3 ^ 2 + 8 * x4 ^ 2 = (n : ℤ) →
    x1 ≡ 12 [ZMOD 20] → x2 ≡ 12 [ZMOD 20] → x3 ≡ 12 [ZMOD 20] → x4 ≡ 12 [ZMOD 20] →
    ∃ y1 y2 y3 y4 : ℤ,
      y1 ^ 2 + 2 * y2 ^ 2 + 4 * y3 ^ 2 + 8 * y4 ^ 2 = 256 * (n : ℤ) ∧
      y1 ≡ 12 [ZMOD 20] ∧ y2 ≡ 12 [ZMOD 20] ∧ y3 ≡ 12 [ZMOD 20] ∧ y4 ≡ 12 [ZMOD 20]

theorem prove_claim_1 : claim_1 := by
  intro n x1 x2 x3 x4 h h1 h2 h3 h4
  have hbase : (16 : ℤ) * 12 ≡ 12 [ZMOD 20] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-9, by ring⟩
  have k1 : 16 * x1 ≡ 12 [ZMOD 20] := (h1.mul_left 16).trans hbase
  have k2 : 16 * x2 ≡ 12 [ZMOD 20] := (h2.mul_left 16).trans hbase
  have k3 : 16 * x3 ≡ 12 [ZMOD 20] := (h3.mul_left 16).trans hbase
  have k4 : 16 * x4 ≡ 12 [ZMOD 20] := (h4.mul_left 16).trans hbase
  refine ⟨16 * x1, 16 * x2, 16 * x3, 16 * x4, ?_, k1, k2, k3, k4⟩
  rw [← h]
  ring
/-- The generalized m-gonal number p_m(l) = (m-2)/2 * l^2 - (m-4)/2 * l,
    over the rationals (l is an integer, embedded into Q). -/
noncomputable def polygonalQ (m : ℕ) (l : ℤ) : ℚ :=
  (((m : ℚ) - 2) * (l : ℚ) ^ 2 - ((m : ℚ) - 4) * (l : ℚ)) / 2

/-- The Diophantine equation p_m(l1) + 2 p_m(l2) + 4 p_m(l3) + 8 p_m(l4) = n
    is solvable over the integers. -/
def polygonalRepSolvable (m n : ℕ) : Prop :=
  ∃ l1 l2 l3 l4 : ℤ,
    polygonalQ m l1 + 2 * polygonalQ m l2 + 4 * polygonalQ m l3 + 8 * polygonalQ m l4 = (n : ℚ)

/-- Theorem 1.2.  For m in {7,9,10,11,12,13,14} there is an explicit constant
    C_m (Table finalbounds) such that polygonalRepSolvable holds for every
    n >= C_m, with the Extra restriction n not congruent to 4 mod 16 when m=12.
    Constants: C_7=4.8e80, C_9=1.5e84, C_10=5.33e85, C_11=4.93e86,
    C_12=5.31e87, C_13=5.19e88, C_14=2.13e89. -/
def claim_2 : Prop :=
  ∀ m : ℕ, m = 7 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 →
    (∃ C : ℕ,
      (∀ n : ℕ, C ≤ n → (m = 12 → ¬ ((n : ℤ) ≡ 4 [ZMOD 16])) → polygonalRepSolvable m n))

end Audit.A3664
