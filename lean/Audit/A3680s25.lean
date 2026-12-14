import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3680s25

def suppFinset {F : Type} [Field F] [DecidableEq F] {k : ℕ} (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter fun i => v i ≠ 0
def gammaJ {k h : ℕ} (Γ : Fin h → Finset (Fin k)) (J : Finset (Fin h)) (I : Finset (Fin k)) : Finset (Fin h) :=
  J.filter fun j => ∃ i ∈ I, i ∈ Γ j
def hasPerfectMatching {k h : ℕ} (Γ : Fin h → Finset (Fin k)) (I : Finset (Fin h)) (J : Finset (Fin k)) : Prop :=
  ∃ f : Fin h → Fin k, (∀ i ∈ I, f i ∈ J ∧ f i ∈ Γ i) ∧ (∀ i ∈ I, ∀ i' ∈ I, f i = f i' → i = i') ∧ (∀ j ∈ J, ∃ i ∈ I, f i = j)
def inGeneralPosition {F : Type} [Field F] {k h : ℕ} (cvec : Fin h → Fin k → F) (Γ : Fin h → Finset (Fin k)) : Prop :=
  ∀ I : Finset (Fin h), ∀ J : Finset (Fin k), hasPerfectMatching Γ I J → LinearIndependent F (fun i : I => fun j : J => cvec i.1 j.1)
def isEliminated {F : Type} [Field F] [DecidableEq F] {k h : ℕ} (cvec : Fin h → Fin k → F) (Γ : Fin h → Finset (Fin k)) (J : Finset (Fin h)) (mu : Fin h → F) (Ielim : Finset (Fin k)) : Prop :=
  (∀ j ∈ J, mu j ≠ 0) ∧ Ielim = (J.biUnion Γ) \ suppFinset (∑ j ∈ J, mu j • cvec j)
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (k h : ℕ) (Γ : Fin h → Finset (Fin k)) (cvec : Fin h → Fin k → F),
    (∀ j, suppFinset (cvec j) = Γ j) → inGeneralPosition cvec Γ →
    ∀ (J : Finset (Fin h)) (mu : Fin h → F) (Ielim : Finset (Fin k)),
      isEliminated cvec Γ J mu Ielim →
      ∀ I' : Finset (Fin k), I' ⊆ Ielim → I'.card < (gammaJ Γ J I').card

end Audit.A3680s25
