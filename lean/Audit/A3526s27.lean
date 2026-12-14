import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s27

def groundSet (n : Nat) : Finset Nat := Finset.Icc 1 n
def matchingNumber (F : Finset (Finset Nat)) : Nat :=
  (F.powerset.filter (fun G => ∀ a ∈ G, ∀ b ∈ G, a ≠ b → Disjoint a b)).sup Finset.card
def emcMax (n k s : Nat) : Nat :=
  (((groundSet n).powersetCard k).powerset.filter (fun F => matchingNumber F ≤ s)).sup Finset.card
def claim_1 : Prop :=
  ∀ n k s : Nat, 0 < n → 0 < k → 0 < s → (s + 1) * k ≤ n →
    emcMax n k s ≤ emcMax (n - 1) k s + emcMax (n - 1) (k - 1) s

end Audit.A3526s27
