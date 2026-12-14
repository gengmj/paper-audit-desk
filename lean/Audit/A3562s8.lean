import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s8

def sumSet {alpha : Type*} [DecidableEq alpha] [Add alpha] (A B : Finset alpha) : Finset alpha := (A ×ˢ B).image (fun p => p.1 + p.2)
def iterSum {alpha : Type*} [DecidableEq alpha] [Add alpha] [Zero alpha] (A : Finset alpha) : Nat -> Finset alpha
  | 0 => {0}
  | k + 1 => sumSet (iterSum A k) A
def claim_1 : Prop :=
  ∀ n : Nat, ∀ e0 e1 e2 : Real, 0 < e0 -> e0 < 1 -> 0 < e1 -> e1 < e0 -> 0 < e2 -> e2 < e1 ->
    ∃ C : Nat, 0 < C ∧
      ∀ p : Nat, Fact p.Prime -> (p : Real) > (n : Real) ^ ((n : Real) / 2) ->
        ∀ dpm : Real, 1 ≤ dpm -> dpm ≤ (n : Real) ->
          ∀ Lambda : Finset (ZMod p), Lambda.Nonempty ->
            (C : Real)⁻¹ * (2 : Real) ^ (-((n : Real) - dpm)) * (p : Real) ≤ (Lambda.card : Real) ∧
            (Lambda.card : Real) ≤ (C : Real) * (2 : Real) ^ (-((n : Real) - dpm)) * (p : Real) ∧
            ∀ k : Nat, 4 ≤ k ->
              ((iterSum Lambda k).card : Real) ≤ ((Nat.choose (C + k - 3) (k - 2) : Nat) : Real) * (C : Real) * (2 : Real) ^ (-((n : Real) - dpm)) * (p : Real)

end Audit.A3562s8
