import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s3

def AdjOf {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if i = j then ∑ k, M i k else - M i j

def LoopyOfAdj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then ∑ k, A i k else - A i j

def GraphReach {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) : Prop :=
  Relation.ReflTransGen (fun x y => x ≠ y ∧ A x y ≠ 0) i j

def IsLoopyMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  M.IsSymm ∧ (∀ i j : Fin m, i ≠ j → M i j ≤ 0) ∧ (∀ i : Fin m, 0 ≤ ∑ j, M i j) ∧
    (∀ i j : Fin m, GraphReach (AdjOf M) i j)

def StrictlyLoopyMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ i : Fin m, 0 < ∑ j, M i j

def LoopLessMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i : Fin m, ∑ j, M i j = 0

def EmbB {n m : ℕ} (h : m ≤ n) (i : Fin m) : Fin n :=
  ⟨i.val, by have hi := i.isLt; omega⟩

def EmbI {n m : ℕ} (h : m ≤ n) (i : Fin (n - m)) : Fin n :=
  ⟨m + i.val, by have hi := i.isLt; omega⟩

noncomputable def QRedOf {n m : ℕ} (h : m ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => Q (EmbB h i) (EmbB h j) -
    ∑ p : Fin (n - m), ∑ q : Fin (n - m),
      Q (EmbB h i) (EmbI h p) *
        ((Matrix.submatrix Q (EmbI h) (EmbI h))⁻¹ p q) *
        Q (EmbI h q) (EmbB h j)

def embPred {n l : ℕ} (h : l < n) (i : Fin (n - (l + 1))) : Fin (n - l) :=
  Fin.castLE (by omega) i

def lastIdx {n l : ℕ} (h : l < n) : Fin (n - l) :=
  ⟨n - l - 1, by omega⟩

noncomputable def claim_1 : Prop :=
  ∀ (n m : ℕ) (h2 : 2 ≤ m) (hmn : m < n) (A : Matrix (Fin n) (Fin n) ℝ),
    A.IsSymm →
    (∀ i j : Fin n, 0 ≤ A i j) →
    (∀ i j : Fin n, GraphReach A i j) →
    ∃ Qseq : ∀ l : ℕ, Matrix (Fin (n - l)) (Fin (n - l)) ℝ,
      Qseq 0 = LoopyOfAdj A ∧
      (∀ (l : ℕ) (hl : l < n - m) (i j : Fin (n - (l + 1))),
        Qseq (l + 1) i j =
          Qseq l (embPred (by omega) i) (embPred (by omega) j) -
            Qseq l (embPred (by omega) i) (lastIdx (by omega)) *
              Qseq l (lastIdx (by omega)) (embPred (by omega) j) /
              Qseq l (lastIdx (by omega)) (lastIdx (by omega))) ∧
      (∀ (l : ℕ) (hl : l < n - m),
        Qseq l (lastIdx (by omega)) (lastIdx (by omega)) ≠ 0) ∧
      (∀ l : ℕ, l ≤ n - m → IsLoopyMat (Qseq l)) ∧
      (∀ l : ℕ, l ≤ n - m → StrictlyLoopyMat (LoopyOfAdj A) →
        StrictlyLoopyMat (Qseq l)) ∧
      (∀ l : ℕ, l ≤ n - m → LoopLessMat (LoopyOfAdj A) →
        LoopLessMat (Qseq l)) ∧
      (∀ l : ℕ, l ≤ n - m → StrictlyLoopyMat (Qseq l) →
        l = 0 ∧ StrictlyLoopyMat (LoopyOfAdj A) ∨
          0 < l ∧ StrictlyLoopyMat (Qseq (l - 1))) ∧
      (∀ i j : Fin m,
        Qseq (n - m) (Fin.cast (by omega : m = n - (n - m)) i)
            (Fin.cast (by omega : m = n - (n - m)) j) =
          QRedOf (by omega) (LoopyOfAdj A) i j) ∧
      (∀ (l : ℕ) (hl : l < n - m) (i : Fin (n - (l + 1))),
        (∑ j, Qseq (l + 1) i j) = AdjOf (Qseq (l + 1)) i i ∧
        (AdjOf (Qseq l) (lastIdx (by omega)) (lastIdx (by omega)) = 0 →
          (∑ j, Qseq (l + 1) i j) =
            AdjOf (Qseq l) (embPred (by omega) i) (embPred (by omega) i)) ∧
        (0 < AdjOf (Qseq l) (lastIdx (by omega)) (lastIdx (by omega)) →
          (∑ j, Qseq (l + 1) i j) =
            AdjOf (Qseq l) (embPred (by omega) i) (embPred (by omega) i) +
              AdjOf (Qseq l) (embPred (by omega) i) (lastIdx (by omega)) *
                (1 -
                  (Qseq l (lastIdx (by omega)) (lastIdx (by omega)) -
                    AdjOf (Qseq l) (lastIdx (by omega)) (lastIdx (by omega))) /
                  ((Qseq l (lastIdx (by omega)) (lastIdx (by omega)) -
                    AdjOf (Qseq l) (lastIdx (by omega)) (lastIdx (by omega))) +
                    AdjOf (Qseq l) (lastIdx (by omega)) (lastIdx (by omega))))))

end Audit.A3629s3
