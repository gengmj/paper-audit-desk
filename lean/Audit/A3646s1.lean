import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3646s1

def triCount (s : Nat) (col : Fin s → Fin s → Bool) : Nat :=
  ∑ a : Fin s, ∑ b : Fin s, ∑ c : Fin s,
    if a < b ∧ b < c ∧ col a b = true ∧ col b c = true ∧ col a c = false then 1 else 0

def tourneyCount (s : Nat) (o : Fin s → Fin s → Bool) : Nat :=
  ∑ a : Fin s, ∑ b : Fin s, ∑ c : Fin s,
    if a < b ∧ b < c ∧ ((o a b = true ∧ o b c = true ∧ o c a = true) ∨ (o a c = true ∧ o c b = true ∧ o b a = true)) then 1 else 0

def F2fun (s : Nat) : Nat :=
  Finset.univ.sup (fun col => triCount s col)

def Tfun (s : Nat) : Nat :=
  Finset.univ.sup (fun o => if ∀ a b : Fin s, a ≠ b → o a b ≠ o b a then tourneyCount s o else 0)

def claim_1 : Prop :=
  ∀ s : Nat, 0 < s → F2fun s = Tfun s

end Audit.A3646s1
