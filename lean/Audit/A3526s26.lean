import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s26

def claim_1 : Prop :=
  ∀ (n k s : ℕ), 1 ≤ n → 1 ≤ k → 1 ≤ s → n ≥ k * (s + 1) →
  ∀ (ff : Finset (Finset (Fin n))),
  (∀ A ∈ ff, A.card = k) →
  (¬ ∃ (m : Finset (Finset (Fin n))), m.card = s + 1 ∧
    (∀ A ∈ m, A ∈ ff) ∧
    (∀ A ∈ m, ∀ B ∈ m, A ≠ B → Disjoint A B)) →
  ff.card ≤ s * Nat.choose (n - 1) (k - 1)

end Audit.A3526s26
