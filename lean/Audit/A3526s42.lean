import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s42

def claim_1 : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ s₀ : ℕ, ∀ s : ℕ, s ≥ s₀ →
  ∀ l t : ℕ, ∀ Y : Type*, [Fintype Y] →
  ∀ ff : Fin (s + 1) → Finset (Finset Y),
  (∀ i : Fin (s + 1), ∀ A ∈ ff i, A.card = l) →
  (¬ ∃ F : Fin (s + 1) → Finset Y,
    (∀ i, F i ∈ ff i) ∧
    (∀ i j : Fin (s + 1), i ≠ j → Disjoint (F i) (F j))) →
  (∀ i j : Fin (s + 1), i < j → ff j ⊆ ff i) →
  (Fintype.card Y ≥ t * l) →
  ∀ x q : ℕ, x ≤ s + 1 → q ≤ s + 1 → q > 0 →
  ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
  ((ff ⟨s, Nat.lt_succ_self s⟩ : Finset (Finset Y)).card : ℝ) =
    α * (Nat.choose (Fintype.card Y) l : ℝ) →
  (α + ε) * (t : ℝ) ≤ (s * x : ℝ) / (q : ℝ) →
  t ≥ s + x + 1 →
  (∑ i : Fin s, ((ff (Fin.castSucc i) : Finset (Finset Y)).card : ℝ)) +
    (q : ℝ) * ((ff ⟨s, Nat.lt_succ_self s⟩ : Finset (Finset Y)).card : ℝ) ≤
    (s : ℝ) * (Nat.choose (Fintype.card Y) l : ℝ)

end Audit.A3526s42
