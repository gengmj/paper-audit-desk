import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s4

def EdgeOf {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ Q i j < 0

def PathInOf {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (i j : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => EdgeOf Q a b ∧ b ∈ S) i j

def SelfLoopOf {m : Type*} [Fintype m] (Q : Matrix m m ℝ) (i : m) : Prop :=
  0 < ∑ j, Q i j

def AugEdgeOf {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Option (Fin n) → Option (Fin n) → Prop
  | some i, some j => EdgeOf Q i j
  | some i, none => SelfLoopOf Q i
  | none, some i => SelfLoopOf Q i
  | none, none => False

def AugPathOf {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)) (i : Fin n) : Prop :=
  Relation.ReflTransGen
    (fun a b => AugEdgeOf Q a b ∧ (b = none ∨ ∃ x : Fin n, b = some x ∧ (x = i ∨ x ∉ α)))
    (some i) none

def LoopyLaplacianOf {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i j : Fin n, i ≠ j → Q i j ≤ 0) ∧ ∀ i : Fin n, 0 ≤ ∑ j, Q i j

def IrreducibleOf {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (EdgeOf Q) i j

noncomputable def QredOf {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)) :
    Matrix {x // x ∈ α} {x // x ∈ α} ℝ :=
  Matrix.submatrix Q (fun x : {x // x ∈ α} => x.val) (fun x : {x // x ∈ α} => x.val)
    - Matrix.submatrix Q (fun x : {x // x ∈ α} => x.val) (fun x : {x // x ∉ α} => x.val)
      * (Matrix.submatrix Q (fun x : {x // x ∉ α} => x.val) (fun x : {x // x ∉ α} => x.val))⁻¹
      * Matrix.submatrix Q (fun x : {x // x ∉ α} => x.val) (fun x : {x // x ∈ α} => x.val)

def claim_1 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)),
    LoopyLaplacianOf Q →
    IrreducibleOf Q →
    α ⊂ Finset.univ →
    2 ≤ α.card →
    let Qred := QredOf Q α
    (∀ i : Fin n, ∀ hi : i ∈ α, ∀ j : Fin n, ∀ hj : j ∈ α, i ≠ j →
      (Qred ⟨i, hi⟩ ⟨j, hj⟩ < 0 ↔
        PathInOf Q (insert i (insert j αᶜ)) i j)) ∧
    (∀ i : Fin n, ∀ hi : i ∈ α,
      (SelfLoopOf Qred ⟨i, hi⟩ ↔ AugPathOf Q α i) ∧
      (SelfLoopOf Qred ⟨i, hi⟩ ↔
        (SelfLoopOf Q i ∨ ∃ j : Fin n, j ∉ α ∧ SelfLoopOf Q j ∧
          PathInOf Q (insert i (insert j αᶜ)) i j))) ∧
    (∀ β : Finset (Fin n), β ⊆ αᶜ →
      (∀ x : Fin n, x ∈ β → ∀ y : Fin n, y ∈ β → PathInOf Q β x y) →
      (∀ i : Fin n, ∀ hi : i ∈ α, ∀ j : Fin n, ∀ hj : j ∈ α, i ≠ j →
        (∃ b : Fin n, b ∈ β ∧ EdgeOf Q i b) →
        (∃ b : Fin n, b ∈ β ∧ EdgeOf Q j b) →
        Qred ⟨i, hi⟩ ⟨j, hj⟩ < 0) ∧
      ((∃ b : Fin n, b ∈ β ∧ SelfLoopOf Q b) →
        ∀ i : Fin n, ∀ hi : i ∈ α,
          (∃ b : Fin n, b ∈ β ∧ EdgeOf Q i b) → SelfLoopOf Qred ⟨i, hi⟩))

end Audit.A3629s4
