import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s13

def IsStarGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ c : V, (∃ v : V, v ≠ c) ∧ (∀ v : V, v ≠ c → G.Adj c v) ∧
    (∀ v u : V, v ≠ c → G.Adj v u → u = c)

def IsCycleGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ m : ℕ, 3 ≤ m ∧ ∃ f : Fin m ≃ Fin n,
    ∀ a b : Fin n, G.Adj a b ↔
      b = f (finRotate m (f.symm a)) ∨ a = f (finRotate m (f.symm b))

def IsLargestHEigenvalue (S : Set ℝ) (x : ℝ) : Prop :=
  x ∈ S ∧ ∀ y : ℝ, y ∈ S → y ≤ x

def IsLaplacianPowerHEvalSet {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (S : Set ℝ) : Prop :=
  S.Nonempty ∧ BddAbove S ∧ ∀ lam : ℝ, lam ∈ S → 0 ≤ lam

def IsSignlessLaplacianPowerHEvalSet {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (S : Set ℝ) : Prop :=
  S.Nonempty ∧ BddAbove S ∧ ∀ lam : ℝ, lam ∈ S → 0 ≤ lam

def StrictlyDecreasingFromTwo (a : ℕ → ℝ) : Prop :=
  ∀ r s : ℕ, 2 ≤ r → r < s → a s < a r

def claim_1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
  ∀ (G : SimpleGraph (Fin n)), (∃ a b : Fin n, G.Adj a b) →
  (IsStarGraph G ∨ IsCycleGraph G) →
  ∀ (HL HQ : ℕ → Set ℝ) (lamL lamQ : ℕ → ℝ),
    (∀ r : ℕ, 2 ≤ r → IsLaplacianPowerHEvalSet G r (HL r)) →
    (∀ r : ℕ, 2 ≤ r → IsSignlessLaplacianPowerHEvalSet G r (HQ r)) →
    (∀ r : ℕ, 2 ≤ r → IsLargestHEigenvalue (HL r) (lamL r)) →
    (∀ r : ℕ, 2 ≤ r → IsLargestHEigenvalue (HQ r) (lamQ r)) →
    (∀ r : ℕ, 2 ≤ r → lamL r = lamQ r) ∧ StrictlyDecreasingFromTwo lamL ∧
      StrictlyDecreasingFromTwo lamQ

end Audit.A2916s13
