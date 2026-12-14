import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s28

def intervalNs (n : ℕ) : Finset ℕ := Finset.Icc 1 n
def binomFam (n r : ℕ) : Finset (Finset ℕ) := (intervalNs n).powersetCard r
def starFam (n r x : ℕ) : Finset (Finset ℕ) := (binomFam n r).filter (fun F => x ∈ F)
def intersectingFam (F : Finset (Finset ℕ)) : Prop := ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty
def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ := if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A
def shiftFam (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (fun A => if shiftSet i j A ∈ F then A else shiftSet i j A)
def shiftedFam (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ i ∈ intervalNs n, ∀ j ∈ intervalNs n, j < i → shiftFam i j F = F
def cSet (r : ℕ) : Finset ℕ := Finset.Icc 2 (r + 1)
def claim_1 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2 * r < n →
    ∀ Fp : Finset (Finset ℕ), Fp ⊆ binomFam n r → intersectingFam Fp → shiftedFam n Fp →
      cSet r ∈ Fp →
      ∃ phi phiPrime : Finset ℕ → Finset ℕ,
        (∀ F ∈ Fp, phiPrime F ∈ starFam n r 1) ∧
        (∀ A ∈ Fp, ∀ B ∈ Fp, phiPrime A = phiPrime B → A = B) ∧
        phiPrime (cSet r) = cSet r ∧
        (∀ F ∈ Fp, F ≠ cSet r → phiPrime F = phi F) ∧
        (∀ F ∈ Fp, 1 ∈ F → phi F = F) ∧
        (∀ F ∈ Fp, 1 ∉ F → ∃ k : ℕ, phi F = (F \ intervalNs (2 * k)) ∪ (intervalNs (2 * k) \ F) ∧
          (F ∩ intervalNs (2 * k)).card = k)

end Audit.A3081s28
