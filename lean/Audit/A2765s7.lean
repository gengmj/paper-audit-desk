import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s7

noncomputable def adjMat {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact Matrix.of fun i j => if G.Adj i j then (1 : ℝ) else 0

def eigenSet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {x : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ M.mulVec v = x • v}

noncomputable def muN {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sInf (eigenSet (adjMat G))

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact G.edgeFinset.card

def IsCliqueFinset {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

def CliqueNumberEq {n : ℕ} (G : SimpleGraph (Fin n)) (ω : ℕ) : Prop :=
  (∃ S : Finset (Fin n), IsCliqueFinset G S ∧ S.card = ω) ∧
  ∀ S : Finset (Fin n), IsCliqueFinset G S → S.card ≤ ω

def claim_1 : Prop :=
  ∀ n m ω : ℕ, ∀ G : SimpleGraph (Fin n),
    edgeCount G = m → CliqueNumberEq G ω →
    muN G < -(2 / (ω : ℝ)) * ((2 * (m : ℝ)) / (n : ℝ) ^ 2) ^ ω * (n : ℝ)

end Audit.A2765s7
