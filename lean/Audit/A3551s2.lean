import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s2

noncomputable def densA (r n : ℕ) (G : Finset (Finset (Fin n))) : ℝ :=
  (G.card : ℝ) / (Nat.choose n r : ℝ)
def interCardA (n : ℕ) (G : Finset (Finset (Fin n))) (A : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact (Finset.univ.filter (fun t : Finset (Fin n) => t.card = 1 ∧ ∀ S ∈ A, Disjoint t S ∧ (t ∪ S) ∈ G)).card
def typicalA (n r h : ℕ) (c : ℝ) (G : Finset (Finset (Fin n))) : Prop :=
  ∀ A : Finset (Finset (Fin n)), (∀ S ∈ A, S.card = r - 1) → A.card ≤ h →
    (interCardA n G A : ℝ) ≤ (densA r n G) ^ A.card * (n : ℝ) + (A.card : ℝ) * c * (densA r n G) ^ A.card * (n : ℝ) ∧
    (densA r n G) ^ A.card * (n : ℝ) - (A.card : ℝ) * c * (densA r n G) ^ A.card * (n : ℝ) ≤ (interCardA n G A : ℝ)
def embSetA (n m : ℕ) (G : Finset (Finset (Fin n))) (H : Finset (Finset (Fin m))) (F : Finset (Fin m)) (φ : Fin m → Fin n) : Finset (Fin m → Fin n) := by
  classical
  exact Finset.univ.filter (fun ψ : Fin m → Fin n => Function.Injective ψ ∧ (∀ x ∈ F, ψ x = φ x) ∧ ∀ f ∈ H, ¬ f ⊆ F → Finset.image ψ f ∈ G)
def claim_1 : Prop :=
  ∀ (n r h m : ℕ) (c : ℝ) (G : Finset (Finset (Fin n))) (H : Finset (Finset (Fin m))) (F : Finset (Fin m)) (φ : Fin m → Fin n),
    1 ≤ r →
    (∀ e ∈ G, e.card = r) →
    typicalA n r h c G →
    c < ((h : ℝ) ^ 2)⁻¹ →
    (∀ e ∈ H, e.card = r) →
    F ⊆ H.biUnion id →
    (∀ x ∈ F, ∀ y ∈ F, φ x = φ y → x = y) →
    H.card ≤ h →
    let eE : ℕ := (H.filter (fun f => ¬ f ⊆ F)).card
    let vE : ℕ := (H.biUnion id \ F).card
    (embSetA n m G H F φ).card ≤ (1 + ((eE : ℝ) + 1) * c) * (densA r n G) ^ eE * (n : ℝ) ^ vE ∧
    (1 - ((eE : ℝ) + 1) * c) * (densA r n G) ^ eE * (n : ℝ) ^ vE ≤ ((embSetA n m G H F φ).card : ℝ)

end Audit.A3551s2
