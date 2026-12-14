import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s7

open scoped Classical
structure Hypergraph (α : Type*) where
  edges : Finset (Finset α)
def Hypergraph.degree {α : Type*} [DecidableEq α] (H : Hypergraph α) (v : α) : ℕ :=
  (H.edges.filter fun e => v ∈ e).card
def Hypergraph.IsLinear {α : Type*} [DecidableEq α] (H : Hypergraph α) : Prop :=
  ∀ e ∈ H.edges, ∀ f ∈ H.edges, e ≠ f → (e ∩ f).card ≤ 1
def Hypergraph.IsUniform {α : Type*} (H : Hypergraph α) (r : ℕ) : Prop :=
  ∀ e ∈ H.edges, e.card = r
def claim_1 : Prop :=
  ∃ thr : ℕ → ℕ, (∀ r : ℕ, 0 < thr r) ∧ ∀ (r N C D N0 D0 C0 : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (H : Hypergraph α),
    0 < 1 / (N0 : ℝ) → 0 < 1 / (D0 : ℝ) → 0 < 1 / (C0 : ℝ) →
    1 / (N0 : ℝ) ≤ (thr r : ℝ)⁻¹ → 1 / (D0 : ℝ) ≤ (thr r : ℝ)⁻¹ → 1 / (C0 : ℝ) ≤ (thr r : ℝ)⁻¹ →
    (1 : ℝ) / (r : ℝ) ≤ 1 / 3 → N0 ≤ N → C0 ≤ C → D0 ≤ D → Fintype.card α = N →
    H.IsLinear → N = Fintype.card α → (∀ v : α, Hypergraph.degree H v ≤ D) →
    (∀ e ∈ H.edges, e.card ≤ r) →
    ∃ (β : Type*) (_ : Fintype β) (_ : DecidableEq β) (emb : α → β),
      Function.Injective emb ∧ ∃ Hunif : Hypergraph β, Hunif.IsLinear ∧ Hunif.IsUniform r ∧
      (∀ e ∈ H.edges, ∃ e' ∈ Hunif.edges, e' ∩ (Finset.univ.image emb) = e.image emb) ∧
      (∀ e' ∈ Hunif.edges, e' ∩ (Finset.univ.image emb) ≠ ∅ →
        (∃ e ∈ H.edges, e' ∩ (Finset.univ.image emb) = e.image emb) ∨ (e' ∩ (Finset.univ.image emb)).card = 1) ∧
      (∀ v : β, (D : ℤ) - (C : ℤ) ≤ (Hypergraph.degree Hunif v : ℤ) ∧ Hypergraph.degree Hunif v ≤ D) ∧
      (∀ a : α, (D : ℤ) - (C : ℤ) ≤ (Hypergraph.degree H a : ℤ) → Hypergraph.degree Hunif (emb a) = Hypergraph.degree H a) ∧
      Fintype.card β ≤ r * (r - 1) ^ 2 * D ^ 3 * N

end Audit.A3635s7
