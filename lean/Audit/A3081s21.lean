import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s21

def intervalNs (n : ℕ) : Finset ℕ := Finset.Icc 1 n
def binomFam (n r : ℕ) : Finset (Finset ℕ) := (intervalNs n).powersetCard r
def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ := if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A
def shiftFam (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (fun A => if shiftSet i j A ∈ F then A else shiftSet i j A)
def cSet (r : ℕ) : Finset ℕ := Finset.Icc 2 (r + 1)
def kFamOf (n : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  insert X ((binomFam n 3).filter (fun K => 2 ≤ (K ∩ X).card))
def kFam (n : ℕ) : Finset (Finset ℕ) := kFamOf n (intervalNs 3)
def hFamOf (n r : ℕ) (z : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  insert X ((binomFam n r).filter (fun F => z ∈ F ∧ (F ∩ X).Nonempty))
def hFam (n r : ℕ) : Finset (Finset ℕ) := hFamOf n r 1 (cSet r)
def claim_1 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2 * r < n →
    ∀ i ∈ intervalNs n, ∀ j ∈ intervalNs n,
      ((i ∈ intervalNs 3 ↔ j ∈ intervalNs 3) →
        shiftFam i j (kFam n) = kFam n ∧ shiftFam i j (hFam n r) = hFam n r) ∧
      ((¬ ((i ∈ intervalNs 3) ↔ (j ∈ intervalNs 3))) →
        (∃ Xp : Finset ℕ, shiftFam i j (kFam n) = kFamOf n Xp ∧
          (i ∈ Xp ↔ j ∈ intervalNs 3) ∧ (j ∈ Xp ↔ i ∈ intervalNs 3)) ∧
        (∃ Yp : Finset ℕ, ∃ zp : ℕ, shiftFam i j (hFam n r) = hFamOf n r zp Yp ∧
          ((i ∈ Yp ↔ j ∈ cSet r) ∧ (j ∈ Yp ↔ i ∈ cSet r) ∨
           (zp = j ∧ i ∈ Yp ∨ zp = i ∧ j ∈ Yp)))) ∧
      ((i ∈ cSet r ∧ j ∈ cSet r ∨ i ∉ cSet r ∧ j ∉ cSet r ∧ i ≠ 1 ∧ j ≠ 1 ∨ i = 1 ∧ j = 1) →
        shiftFam i j (hFam n r) = hFam n r)

end Audit.A3081s21
