import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s31

def SuppFin {k : ℕ} {F : Type*} [Zero F] [DecidableEq F] (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter fun i => v i ≠ 0

def GammaFin {k h : ℕ} (E : Finset (Fin k × Fin h)) (j : Fin h) : Finset (Fin k) :=
  Finset.univ.filter fun i => (i, j) ∈ E

def GammaJFin {k h : ℕ} (E : Finset (Fin k × Fin h)) (J : Finset (Fin h)) (I : Finset (Fin k)) : Finset (Fin h) :=
  J.filter fun j => ∃ i ∈ I, (i, j) ∈ E

def PerfectMatchingFin {k h : ℕ} (E : Finset (Fin k × Fin h)) (I : Finset (Fin k)) (J : Finset (Fin h)) : Prop :=
  ∃ f : Fin k → Fin h, (∀ i ∈ I, f i ∈ J ∧ (i, f i) ∈ E) ∧ Set.InjOn f I ∧ ∀ j ∈ J, ∃ i ∈ I, f i = j

def SupportsMatchingFin {k h : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (E : Finset (Fin k × Fin h)) (c : Fin h → Fin k → F) : Prop :=
  ∀ j, SuppFin (c j) = GammaFin E j

def GeneralPositionFin {k h : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (E : Finset (Fin k × Fin h)) (c : Fin h → Fin k → F) : Prop :=
  ∀ (I : Finset (Fin k)) (J : Finset (Fin h)), I.card = J.card →
    PerfectMatchingFin E I J →
    LinearIndependent F (fun j : J => fun i : I => c j.1 i.1)

def claim_1 : Prop :=
  ∀ (n k h : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F ≥ n →
    ∀ (E : Finset (Fin k × Fin h)) (c : Fin h → Fin k → F)
      (V : Submodule F (Fin k → F)),
      SupportsMatchingFin E c → GeneralPositionFin E c →
      Submodule.span F (Set.range c) = V →
      ∀ S : Finset (Fin k),
        (∃ v ∈ V, SuppFin v = S) ↔
          ∃ (J : Finset (Fin h)) (I : Finset (Fin k)),
            (∀ I' ⊆ I, I.card ≤ I'.card → (GammaJFin E J I').card > I'.card) ∧
            S = (J.biUnion fun j => GammaFin E j) \ I

end Audit.A3663s31
