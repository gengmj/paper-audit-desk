import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s39

def intervalNs (n : ℕ) : Finset ℕ := Finset.Icc 1 n
def binomFam (n r : ℕ) : Finset (Finset ℕ) := (intervalNs n).powersetCard r
def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ := if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A
def shiftFam (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (fun A => if shiftSet i j A ∈ F then A else shiftSet i j A)
def famIso (n : ℕ) (F G : Finset (Finset ℕ)) : Prop :=
  ∃ e : ℕ ≃ ℕ, (∀ x : ℕ, x ∈ intervalNs n ↔ e x ∈ intervalNs n) ∧
    G = F.image (fun A => A.image e)
def cSet (r : ℕ) : Finset ℕ := Finset.Icc 2 (r + 1)
def hFam (n r : ℕ) : Finset (Finset ℕ) :=
  insert (cSet r) ((binomFam n r).filter (fun F => 1 ∈ F ∧ (F ∩ cSet r).Nonempty))
def claim_1 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2 * r < n →
    ∀ i ∈ intervalNs n, ∀ j ∈ intervalNs n,
      ∀ G : Finset (Finset ℕ), famIso n G (hFam n r) →
        ∀ Gp : Finset (Finset ℕ), shiftFam i j Gp = G → famIso n Gp (hFam n r)

end Audit.A3081s39
