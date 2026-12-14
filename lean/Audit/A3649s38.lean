import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s38

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Finset ℕ) (u : ℕ) (k l : ℕ)
  (Γ : ℕ → Finset ℕ) (d : ℕ → ℕ) (e : Finset ℕ → Finset ℕ → ℕ),
  u ∈ V →
  (let A := Γ u;
   let B := V \ (Γ u ∪ {u});
   (∀ v ∈ A, v ∈ V → d v ≥ k + 1) →
   (A.sum (fun v => d v - k - 1)) ≤ (A.sum (fun v => (Γ v ∩ B).card)) ∧
   (A.sum (fun v => (Γ v ∩ B).card)) = e A B ∧
   (e A B) = (A.sum (fun v => (Γ v ∩ A).card)) ∧
   (A.sum (fun v => (Γ v ∩ A).card)) ≤ (V.card - d u - 1) * l)

end Audit.A3649s38
