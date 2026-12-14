import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s6

noncomputable def adjMat {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact Matrix.of fun i j => if G.Adj i j then (1 : ℝ) else 0

noncomputable def qMat {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact Matrix.diagonal (fun i => (G.degree i : ℝ)) + adjMat G

def eigenSet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {x : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ M.mulVec v = x • v}

noncomputable def qSpec {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup (eigenSet (qMat G))

def HasHamiltonianPath {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Fin n, Function.Bijective f ∧
    ∀ k : ℕ, ∀ h : k + 1 < n, G.Adj (f ⟨k, Nat.lt_of_succ_lt h⟩) (f ⟨k + 1, h⟩)

def HasHamiltonianCycle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Fin n, Function.Bijective f ∧
    (∀ k : ℕ, ∀ h : k + 1 < n, G.Adj (f ⟨k, Nat.lt_of_succ_lt h⟩) (f ⟨k + 1, h⟩)) ∧
    (∀ h : 0 < n, G.Adj (f ⟨n - 1, by omega⟩) (f ⟨0, h⟩))

def IsTwoDisjointCompleteUnion {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ A : Set (Fin n), ∀ u v : Fin n,
    G.Adj u v ↔ u ≠ v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∉ A ∧ v ∉ A))

def IsTwoCompleteUnionOneCommonVertex {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ A B : Set (Fin n), ∃ c : Fin n,
    A ∪ B = Set.univ ∧ A ∩ B = {c} ∧
    ∀ u v : Fin n, G.Adj u v ↔ u ≠ v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))

def IsCompleteBipartiteSizes {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ) : Prop :=
  ∃ A : Finset (Fin n), A.card = a ∧ (n - A.card) = b ∧
    ∀ u v : Fin n,
      G.Adj u v ↔ (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A)

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    (qSpec Gᶜ ≤ (n : ℝ) →
      HasHamiltonianPath G ∨ IsTwoDisjointCompleteUnion G ∨
        (Even n ∧ IsCompleteBipartiteSizes G (n / 2 - 1) (n / 2 + 1))) ∧
    (qSpec Gᶜ ≤ (n : ℝ) - 1 →
      HasHamiltonianCycle G ∨ IsTwoCompleteUnionOneCommonVertex G ∨
        (Odd n ∧ IsCompleteBipartiteSizes G (n / 2) ((n + 1) / 2)))

end Audit.A2765s6
