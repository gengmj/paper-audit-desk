import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s2

def ground (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 n

def rSets (n r : ℕ) : Finset (Finset ℕ) :=
  (ground n).powerset.filter (fun A => A.card = r)

def star (n r x : ℕ) : Finset (Finset ℕ) :=
  (rSets n r).filter (fun A => x ∈ A)

def subfamilyAt (A : Finset (Finset ℕ)) (x : ℕ) : Finset (Finset ℕ) :=
  A.filter (fun B => x ∈ B)

def edgeCount (A : Finset (Finset ℕ)) : ℕ :=
  (A.powerset.filter (fun B =>
    B.card = 2 ∧ ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → Disjoint X Y)).card

def claim_1 : Prop :=
  ∀ n r : ℕ, n ≥ r →
    ∀ A : Finset (Finset ℕ), A ⊆ rSets n r →
      edgeCount A ≥
        Nat.choose A.card 2 -
          ∑ x ∈ ground n, Nat.choose (subfamilyAt A x).card 2

end Audit.A3624s2
