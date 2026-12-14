import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s26

def SuppFin {k : ℕ} {F : Type*} [Zero F] [DecidableEq F] (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter fun i => v i ≠ 0

def GammaFin {k h : ℕ} (E : Finset (Fin k × Fin h)) (j : Fin h) : Finset (Fin k) :=
  Finset.univ.filter fun i => (i, j) ∈ E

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
  ∀ (k h : ℕ) (F : Type*) [Field F] [DecidableEq F]
    (E : Finset (Fin k × Fin h)) (c : Fin h → Fin k → F),
    SupportsMatchingFin E c → GeneralPositionFin E c →
    ∀ (J : Finset (Fin h)) (μ : Fin h → F), (∀ j ∈ J, μ j ≠ 0) →
    ∀ (I : Finset (Fin k)),
      I = (J.biUnion fun j => GammaFin E j) \ SuppFin (∑ j ∈ J, μ j • c j) →
      (I.card : ℤ) ≤ (J.card : ℤ) - 1

end Audit.A3663s26
