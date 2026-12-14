import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s1

noncomputable def schurEmb {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (M : Matrix (Fin N) (Fin N) ℝ) (f : ι → Fin N) (g : κ → Fin N) : Matrix ι ι ℝ :=
  M.submatrix f f - M.submatrix f g * (M.submatrix g g)⁻¹ * M.submatrix g f
noncomputable def qacEmb {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (M : Matrix (Fin N) (Fin N) ℝ) (f : ι → Fin N) (g : κ → Fin N) : Matrix ι κ ℝ :=
  - M.submatrix f g * (M.submatrix g g)⁻¹
def loopyLap {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  ∃ A : Matrix (Fin s) (Fin s) ℝ, (∀ i j, A i j = A j i) ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i, M i i = ∑ t, A i t) ∧ (∀ i j, i ≠ j → M i j = -A i j)
def strictWit {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (A : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i, M i i = ∑ t, A i t) ∧ (∀ i j, i ≠ j → M i j = -A i j) ∧ (∃ i, 0 < A i i)
def strictlyLoopy {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) : Prop := ∃ A, strictWit M A
def looplessLap {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  ∃ A : Matrix (Fin s) (Fin s) ℝ, (∀ i j, A i j = A j i) ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i, M i i = ∑ t, A i t) ∧ (∀ i j, i ≠ j → M i j = -A i j) ∧ (∀ i, A i i = 0)
def irredMat {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => M a b ≠ 0) i j
noncomputable def claim_1 : Prop :=
  ∀ (m k : ℕ), 2 ≤ m → ∀ Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ,
    (∀ i j, Q i j = Q j i) → irredMat Q → loopyLap Q →
    let embA : Fin m → Fin (m + k) := Fin.castAdd k
    let embB : Fin k → Fin (m + k) := Fin.natAdd m
    (∃ B : Matrix (Fin k) (Fin k) ℝ, Q.submatrix embB embB * B = 1 ∧ B * Q.submatrix embB embB = 1) ∧
    ((loopyLap Q → loopyLap (schurEmb Q embA embB)) ∧ (strictlyLoopy Q → strictlyLoopy (schurEmb Q embA embB)) ∧ (looplessLap Q → looplessLap (schurEmb Q embA embB))) ∧
    ((∀ i j, 0 ≤ qacEmb Q embA embB i j) ∧
      (((∀ i j, Relation.ReflTransGen (fun a b => Q.submatrix embB embB a b ≠ 0) i j) ∧ (∀ i : Fin m, ∃ j : Fin k, Q (embA i) (embB j) ≠ 0)) → ∀ i j, 0 < qacEmb Q embA embB i j) ∧
      (looplessLap Q → (∀ j, ∑ i, qacEmb Q embA embB i j = 1) ∧ qacEmb Q embA embB = qacEmb Q embA embB))

end Audit.A3629s1
