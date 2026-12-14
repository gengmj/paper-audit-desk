import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s49

def claim_1 : Prop :=
  ∀ (n : ℕ) (k l : ℕ) (V : Finset ℕ)
  (Γ : ℕ → Finset ℕ) (d : ℕ → ℕ) (e : Finset ℕ → Finset ℕ → ℕ),
  n ≥ 1 →
  (∀ u ∈ V, u ∈ V →
    let A := Γ u
    let B := V \ (Γ u ∪ {u})
    (A.sum (fun v => d v - k - 1)) = (V.card - d u - 1) * l) →
  (∀ u v : ℕ, u ∈ V → v ∈ V → u ≠ v →
    ((u ∈ Γ v) → (Γ u ∩ Γ v).card = k) ∧
    ((u ∉ Γ v) → (Γ u ∩ Γ v).card = l))

end Audit.A3649s49
