import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2431s1

def occ12 {n : Nat} (π : Equiv.Perm (Fin n)) : Nat :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ π p.1 < π p.2 ∧
    (∀ c : Fin n, ¬ c < p.1) ∧
    (∀ c : Fin n, ¬ (p.1 < c ∧ c < p.2 ∧ π c < π p.1)) ∧
    (∀ c : Fin n, ¬ (p.2 < c ∧ π c < π p.1)))).card

def claim_1 : Prop :=
  ∀ n : Nat, 2 ≤ n →
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
      occ12 π = Nat.factorial (n - 1))).card = Nat.factorial (n - 1) ∧
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
      occ12 π = 0)).card = Nat.factorial n - Nat.factorial (n - 1)

end Audit.A2431s1
