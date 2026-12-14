import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s36

noncomputable def chiNat {α : Type} [Fintype α] (H : SimpleGraph α) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, H.Colorable k then Nat.find h else 0

noncomputable def copiesCount {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (H : SimpleGraph α) (G : SimpleGraph β) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : α → β =>
    Function.Injective f ∧ ∀ a b : α, H.Adj a b → G.Adj (f a) (f b))).card

noncomputable def edgeCount {β : Type} [Fintype β] [DecidableEq β] (G : SimpleGraph β) : ℕ := by
  classical
  exact G.edgeFinset.card

def claim_1 : Prop :=
  ∀ δ : ℝ, 0 < δ →
  ∀ (α : Type) [Fintype α] [DecidableEq α] (H : SimpleGraph α),
    3 ≤ chiNat H →
    ∃ ε : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (copiesCount H G : ℝ) ≤ ε * (n : ℝ) ^ (Fintype.card α) ∧
      (1 - 1 / ((chiNat H : ℝ) - 1) - ε) * ((n.choose 2 : ℕ) : ℝ) ≤ (edgeCount G : ℝ) →
      ∃ G' : SimpleGraph (Fin n), G' ≤ G ∧ G'.Colorable (chiNat H - 1) ∧
        (edgeCount G : ℝ) - (edgeCount G' : ℝ) ≤ δ * (n : ℝ) ^ 2

end Audit.A3450s36
