import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s9

def PrecedesShift (A B : Finset ℕ) : Prop :=
  A.card = B.card ∧ A ≠ B ∧
    List.Forall₂ (· ≤ ·) (A.sort (· ≤ ·)) (B.sort (· ≤ ·))

def InitialFamily (G : Finset (Finset ℕ)) (k m : ℕ) : Prop :=
  ∀ A B : Finset ℕ, A.card = k → B.card = k →
    A ⊆ Finset.Icc 1 m → B ⊆ Finset.Icc 1 m →
    PrecedesShift A B → B ∈ G → A ∈ G

def MatchingAtMost (Fam : Finset (Finset ℕ)) (s : ℕ) : Prop :=
  ∀ r : ℕ, s < r → ∀ F : Fin r → Finset ℕ,
    (∀ i : Fin r, F i ∈ Fam) →
    ∃ i j : Fin r, i ≠ j ∧ ¬ Disjoint (F i) (F j)

def Shadow (G : Finset (Finset ℕ)) (k m : ℕ) : Finset (Finset ℕ) :=
  (Finset.powersetCard (k - 1) (Finset.Icc 1 m)).filter
    (fun H => ∃ F ∈ G, H ⊆ F)

def IndexF (s k : ℕ) (F : Finset ℕ) : ℕ :=
  Nat.findGreatest
    (fun i => 1 ≤ i ∧ i < k ∧
      i + 1 ≤ (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card) k

def TailF (s k : ℕ) (F : Finset ℕ) : Finset ℕ :=
  F \ Finset.Icc 1 (IndexF s k F * (s + 1) - 1)

def GPlus (G : Finset (Finset ℕ)) (s k : ℕ) (T : Finset ℕ) :
    Finset (Finset ℕ) :=
  G.filter (fun F => TailF s k F = T)

def ResShadow (G : Finset (Finset ℕ)) (k m s : ℕ) :
    Finset (Finset ℕ) :=
  (Shadow G k m).filter
    (fun H => ∃ F ∈ G, TailF s k F ⊆ H ∧ H ⊆ F)

def claim_1 : Prop :=
  ∀ m k s : ℕ, ∀ G : Finset (Finset ℕ),
    0 < k → 0 < s →
    (∀ F ∈ G, F.card = k ∧ F ⊆ Finset.Icc 1 m) →
    InitialFamily G k m →
    MatchingAtMost (Shadow G k m) s →
    ∀ T T' : Finset ℕ,
      T ⊆ Finset.Icc 1 m → T' ⊆ Finset.Icc 1 m → T ≠ T' →
      ResShadow (GPlus G s k T) k m s ∩
        ResShadow (GPlus G s k T') k m s = ∅

end Audit.A3526s9
