import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s1

def codeDot {Fq : Type} [Field Fq] [DecidableEq Fq] {n k : Nat}
    (c : Fin n → Fin k → Fq) (i : Fin n) (x : Fin k → Fq) : Fq :=
  ∑ j, c i j * x j

def codeWeight {Fq : Type} [Field Fq] [DecidableEq Fq] {n k : Nat}
    (c : Fin n → Fin k → Fq) (x : Fin k → Fq) : Nat :=
  (Finset.univ.filter fun i => codeDot c i x ≠ 0).card

def codeHasDistance {Fq : Type} [Field Fq] [DecidableEq Fq] {n k : Nat}
    (c : Fin n → Fin k → Fq) (d : Nat) : Prop :=
  (∀ x : Fin k → Fq, x ≠ 0 → d ≤ codeWeight c x) ∧
    ∃ x : Fin k → Fq, x ≠ 0 ∧ codeWeight c x = d

def claim_1 : Prop :=
  ∀ (Fq : Type) [Field Fq] [DecidableEq Fq] [Fintype Fq]
    (n k d : Nat) (c : Fin n → Fin k → Fq),
    Function.Injective c →
    Submodule.span Fq (Set.range c) = ⊤ →
    (codeHasDistance c d ↔
      ∀ S : Finset (Fin k → Fq), S ⊆ Finset.univ.image c →
        (Module.finrank Fq (Submodule.span Fq (S : Set (Fin k → Fq))) : Int) ≤ (k : Int) - 1 →
        (S.card : Int) ≤ (n : Int) - (d : Int))

end Audit.A3713s1
