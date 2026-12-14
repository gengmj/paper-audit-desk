import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s43

def groundSet (n : Nat) : Finset Nat := Finset.Icc 1 n
def matchingNumber (F : Finset (Finset Nat)) : Nat :=
  (F.powerset.filter (fun G => ∀ a ∈ G, ∀ b ∈ G, a ≠ b → Disjoint a b)).sup Finset.card
def famOf (F : Finset (Finset Nat)) (s : Nat) (S : Finset Nat) : Finset (Finset Nat) :=
  (F.filter (fun A => A ∩ Finset.Icc 1 (s + 1) = S)).image (fun A => A \ S)
def shadowOf (G : Finset (Finset Nat)) (k : Nat) : Finset (Finset Nat) :=
  G.biUnion (fun A => A.powersetCard (k - 1))
def claim_1 : Prop :=
  ∀ n k s : Nat, ∀ F : Finset (Finset Nat), ∀ qprime lam beta c eps : Real,
    0 < eps → c = 1666 / 1000 → matchingNumber F ≤ s →
    qprime * (shadowOf (famOf F s ∅) k).card = (famOf F s ∅).card →
    (shadowOf (famOf F s ∅) k).card = lam * Nat.choose (n - s - 1) (k - 1) →
    (famOf F s ∅).card = beta * Nat.choose (n - s - 1) k →
    (n : Real) = s + (c + eps) * s * (k - 1) →
    lam * qprime = (famOf F s ∅).card / Nat.choose (n - s - 1) (k - 1) →
    beta = (famOf F s ∅).card / Nat.choose (n - s - 1) k →
    beta = lam * qprime * k / (n - s - k) →
    lam * qprime * k / ((c + eps) * s * (k - 1)) ≤ beta →
    (beta ≤ (c - 1) * k / (c ^ 2 * (k - 1)) - eps →
      lam ≤ s * (c - 1) / (qprime * c))

end Audit.A3526s43
