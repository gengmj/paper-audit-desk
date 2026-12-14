import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3559s1

structure QIndex where
  bosonic : List Nat
  fermionic : List Nat

structure YoungDiagram where
  cells : List (Nat × Nat)
  boundary : Nat × Nat → Prop

structure QSystem where
  bosonicRank : Nat
  fermionicRank : Nat
  indices : List QIndex
  values : QIndex → ℂ → ℂ
  diagram : YoungDiagram

def distinguishedIndex (a s : Nat) : QIndex :=
  { bosonic := List.range a, fermionic := List.range s }

def IsPolynomial (f : ℂ → ℂ) : Prop :=
  ∃ p : Polynomial ℂ, ∀ z : ℂ, f z = p.eval z

def constantFunction (c : ℂ) : ℂ → ℂ := fun _ => c

def claim_1 : Prop :=
  ∀ (S : QSystem) (N M : Nat),
    S.diagram.boundary (N, M) →
    (∀ a s : Nat,
      (a, s) ∈ S.diagram.cells →
        IsPolynomial (S.values (distinguishedIndex a s)) ∧
        (S.diagram.boundary (a, s) →
          S.values (distinguishedIndex a s) = constantFunction 1)) →
    ∀ i : QIndex, i ∈ S.indices → IsPolynomial (S.values i)

end Audit.A3559s1
