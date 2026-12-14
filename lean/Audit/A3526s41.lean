import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s41

def groundSet (n : Nat) : Finset Nat := Finset.Icc 1 n
def matchingNumber (F : Finset (Finset Nat)) : Nat :=
  (F.powerset.filter (fun G => ∀ a ∈ G, ∀ b ∈ G, a ≠ b → Disjoint a b)).sup Finset.card
def famOf (F : Finset (Finset Nat)) (s : Nat) (S : Finset Nat) : Finset (Finset Nat) :=
  (F.filter (fun A => A ∩ Finset.Icc 1 (s + 1) = S)).image (fun A => A \ S)
def claim_1 : Prop :=
  ∀ n k s : Nat, 0 < n → 0 < k → 0 < s → (s + 1) * k ≤ n →
    ∀ F : Finset (Finset Nat), F ⊆ (groundSet n).powersetCard k → matchingNumber F ≤ s →
    (∑ i ∈ Finset.Icc 1 (s + 1), (famOf F s {i}).card) + (famOf F s ∅).card ≤
      s * Nat.choose (n - s - 1) (k - 1) →
    F.card ≤ Nat.choose n k - Nat.choose (n - s) k

end Audit.A3526s41
