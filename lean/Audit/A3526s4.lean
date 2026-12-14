import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s4

def PrecedesK (k : ℕ) (G F : Finset ℕ) : Prop :=
  ∃ hG : G.card = k, ∃ hF : F.card = k, G ≠ F ∧
    ∀ i : Fin k, G.orderEmbOfFin hG i ≤ F.orderEmbOfFin hF i

def InitialFamily (m k : ℕ) (ff : Finset (Finset ℕ)) : Prop :=
  ∀ G F : Finset ℕ, F ∈ ff →
    G ∈ Finset.powersetCard k (Finset.Icc 1 m) →
    PrecedesK k G F → G ∈ ff

def MatchingNumberLe (ff : Finset (Finset ℕ)) (s : ℕ) : Prop :=
  ∀ t : Finset (Finset ℕ), t ⊆ ff →
    (∀ A ∈ t, ∀ B ∈ t, A ≠ B → Disjoint A B) → t.card ≤ s

def claim_1 : Prop :=
  ∀ (m k s : ℕ), 0 < m → 0 < k → 0 < s →
    ∀ ff : Finset (Finset ℕ),
      ff ⊆ Finset.powersetCard k (Finset.Icc 1 m) →
      InitialFamily m k ff →
      MatchingNumberLe ff s →
      (Finset.Icc 1 k).image (fun j => j * (s + 1)) ∉ ff ∧
      ∀ F ∈ ff, ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧
        i ≤ (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card

end Audit.A3526s4
