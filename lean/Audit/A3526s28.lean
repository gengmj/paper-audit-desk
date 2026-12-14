import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s28

def family (n : ℕ) := Finset (Finset (Fin n))

def initialSegment (n i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => x.val < i

def familyA (n k s i : ℕ) : family n :=
  Finset.univ.filter fun A =>
    A.card = k ∧
    (A ∩ initialSegment n (i * (s + 1) - 1)).card ≥ i

def claim_1 : Prop :=
  ∀ n k s : ℕ, n ≥ 1 → k ≥ 1 → s ≥ 1 → n = k * (s + 1) →
    s * Nat.choose (n - 1) (k - 1) =
      (familyA n k s k).card

end Audit.A3526s28
