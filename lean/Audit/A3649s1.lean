import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s1

def isClique {n : Nat} (adj : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v

def ksCount {n : Nat} (adj : Fin n → Fin n → Prop) [DecidableRel adj] (s : Nat) : Nat :=
  ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => S.card = s ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v)).card

def cliqueNumberEq {n : Nat} (adj : Fin n → Fin n → Prop) (r : Nat) : Prop :=
  (∃ S : Finset (Fin n), isClique adj S ∧ S.card = r) ∧
    ∀ S : Finset (Fin n), isClique adj S → S.card ≤ r

def turanAdj (r n : Nat) : Fin n → Fin n → Prop :=
  fun u v => u.val % r ≠ v.val % r

instance turanAdjDecidable (r n : Nat) : DecidableRel (turanAdj r n) :=
  fun u v => inferInstanceAs (Decidable (u.val % r ≠ v.val % r))

def claim_1 : Prop :=
  ∀ (n r s : Nat) (adjG : Fin n → Fin n → Prop) [DecidableRel adjG],
    (∀ u v, adjG u v → adjG v u) →
    (∀ u, ¬ adjG u u) →
    cliqueNumberEq adjG r →
    2 ≤ s →
    s ≤ r →
    adjG ≠ turanAdj r n →
    ksCount adjG s < ksCount (turanAdj r n) s

end Audit.A3649s1
