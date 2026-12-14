import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s5

noncomputable def eigR {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℕ) : ℝ :=
  if h : A.IsHermitian ∧ t < m then h.1.eigenvalues ⟨t, h.2⟩ else 0

noncomputable def maxDiag {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  if h : (Finset.univ.image (fun i => A i i)).Nonempty then
    (Finset.univ.image (fun i => A i i)).max' h
  else 0

noncomputable def minDiag {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  if h : (Finset.univ.image (fun i => A i i)).Nonempty then
    (Finset.univ.image (fun i => A i i)).min' h
  else 0

def embAlpha {n k : ℕ} (hk : k ≤ n) (i : Fin k) : Fin n :=
  ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

def embBeta {n k : ℕ} (hk : k ≤ n) (j : Fin (n - k)) : Fin n :=
  ⟨k + j.val, by have hj := j.isLt; omega⟩

noncomputable def schurKeep {n k : ℕ} (hk : k ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Q.submatrix (embAlpha hk) (embAlpha hk)
    - Q.submatrix (embAlpha hk) (embBeta hk)
      * (Q.submatrix (embBeta hk) (embBeta hk))⁻¹
      * Q.submatrix (embBeta hk) (embAlpha hk)

def IsLoopy {m : ℕ} (Q A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i j, A i j = A j i)
    ∧ (∀ i j, i ≠ j → Q i j = -A i j)
    ∧ (∀ i, Q i i = ∑ j, A i j)

def IsLoopLess {m : ℕ} (L A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, i ≠ j → L i j = -A i j)
    ∧ (∀ i, L i i = (∑ j, A i j) - A i i)

def IsConn {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < A a b) i j

noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (_hk2 : 2 ≤ k) (hkn : k < n)
    (Q A L : Matrix (Fin n) (Fin n) ℝ)
    (Qred Ared Lred : Matrix (Fin k) (Fin k) ℝ),
    Q.IsHermitian → IsLoopy Q A → IsConn A → IsLoopLess L A
    → (∀ i j, Q i j = L i j + (if i = j then A i i else 0))
    → Qred = schurKeep (le_of_lt hkn) Q
    → IsLoopy Qred Ared → IsConn Ared → IsLoopLess Lred Ared
    → (∀ i j, Qred i j = Lred i j + (if i = j then Ared i i else 0))
    → ((∀ r : Fin k,
          eigR Q r.val ≤ eigR Qred r.val
          ∧ eigR Qred r.val ≤ eigR (Q.submatrix (embAlpha (le_of_lt hkn)) (embAlpha (le_of_lt hkn))) r.val
          ∧ eigR (Q.submatrix (embAlpha (le_of_lt hkn)) (embAlpha (le_of_lt hkn))) r.val ≤ eigR Q (r.val + n - k))
      ∧ (∀ r : Fin k,
          eigR L r.val + minDiag A ≤ eigR Lred r.val + maxDiag Ared
          ∧ eigR Lred r.val + minDiag Ared ≤ eigR L (r.val + n - k) + maxDiag A))

end Audit.A3629s5
