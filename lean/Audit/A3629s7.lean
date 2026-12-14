import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s7

def embAG {n a : ℕ} (h : a ≤ n) : Fin a → Fin n :=
  fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

def embBG {n a : ℕ} (h : a ≤ n) : Fin (n - a) → Fin n :=
  fun i => ⟨a + i.val, by have hi := i.isLt; omega⟩

def subAAG {n a : ℕ} (h : a ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin a) (Fin a) ℝ :=
  M.submatrix (embAG h) (embAG h)

def subABG {n a : ℕ} (h : a ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin a) (Fin (n - a)) ℝ :=
  M.submatrix (embAG h) (embBG h)

def subBAG {n a : ℕ} (h : a ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n - a)) (Fin a) ℝ :=
  M.submatrix (embBG h) (embAG h)

def subBBG {n a : ℕ} (h : a ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n - a)) (Fin (n - a)) ℝ :=
  M.submatrix (embBG h) (embBG h)

noncomputable def schurG {n a : ℕ} (h : a ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin a) (Fin a) ℝ :=
  subAAG h M - subABG h M * (subBBG h M)⁻¹ * subBAG h M

noncomputable def acG {n a : ℕ} (h : a ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin a) (Fin (n - a)) ℝ :=
  -subABG h M * (subBBG h M)⁻¹

def irredG {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun x y : Fin m => x ≠ y ∧ M x y ≠ 0) i j

noncomputable def claim_1 : Prop :=
  ∀ (n a : ℕ) (ha2 : 2 ≤ a) (han : a < n)
    (Q L : Matrix (Fin n) (Fin n) ℝ) (Δ : Fin n → ℝ),
    (∀ i j, Q i j = Q j i) →
    (∀ i j, i ≠ j → Q i j ≤ 0) →
    (∀ i, Δ i = Q i i - ∑ j ∈ Finset.univ.erase i, -Q i j ∧ 0 ≤ Δ i) →
    Q = L + Matrix.diagonal Δ →
    (∀ i, ∑ j, L i j = 0) →
    irredG Q →
    let h := Nat.le_of_lt han
    let Qred := schurG h Q
    let Lred := schurG h L
    let Qac := acG h Q
    let Lac := acG h L
    let S : Matrix (Fin a) (Fin a) ℝ :=
      Lac * (1 + Matrix.diagonal (fun i : Fin (n - a) => Δ (embBG h i)) * (subBBG h L)⁻¹)⁻¹ *
        Matrix.diagonal (fun i : Fin (n - a) => Δ (embBG h i)) * Lac.transpose
    (irredG Q → irredG Qred) ∧
    (∀ i j : Fin a, Qred i j ≤ subAAG h Q i j ∧
      (if i = j then ∑ k, Qred i k else -Qred i j) ≥
        (if i = j then Δ (embAG h i) else -subAAG h Q i j)) ∧
    (Qred = Lred + Matrix.diagonal (fun i : Fin a => Δ (embAG h i)) + S ∧
      (∀ i j, S i j = S j i) ∧ (∀ i j, 0 ≤ S i j) ∧
      ∀ i : Fin a, (∑ j, Qred i j) = Δ (embAG h i) +
        ∑ j : Fin (n - a), Qac i j * Δ (embBG h j)) ∧
    ((∀ i j : Fin (n - a), Relation.ReflTransGen
        (fun x y : Fin (n - a) => x ≠ y ∧ subBBG h Q x y ≠ 0) i j) →
      (∀ i : Fin a, ∃ j : Fin (n - a), Q (embAG h i) (embBG h j) ≠ 0) →
      (∃ j : Fin (n - a), 0 < Δ (embBG h j)) →
      (∀ i j, 0 < S i j) ∧ (∀ i j, 0 < Qac i j))

end Audit.A3629s7
