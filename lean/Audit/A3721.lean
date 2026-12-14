import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3721

inductive BinTree : Type
| leaf : BinTree
| node : BinTree → BinTree → BinTree

def btSize : BinTree → ℕ
| .leaf => 0
| .node l r => btSize l + btSize r + 1

def btHookProd : BinTree → ℕ
| .leaf => 1
| .node l r => btSize (.node l r) * btHookProd l * btHookProd r

def btNumInc : BinTree → ℕ
| .leaf => 1
| .node l r => (btSize l + btSize r).choose (btSize l) * btNumInc l * btNumInc r

theorem bt_hookProd_pos (T : BinTree) : 0 < btHookProd T := by
  induction T with
  | leaf => simp [btHookProd]
  | node l r ihl ihr =>
    simp only [btHookProd]
    have h : btSize (.node l r) = btSize l + btSize r + 1 := rfl
    exact Nat.mul_pos (Nat.mul_pos (by omega) ihl) ihr

theorem bt_numInc_mul_hookProd (T : BinTree) :
    btNumInc T * btHookProd T = (btSize T).factorial := by
  induction T with
  | leaf => rfl
  | node l r ihl ihr =>
    have ha : btSize l ≤ btSize l + btSize r := Nat.le_add_right _ _
    have hfac : (btSize l + btSize r).choose (btSize l) * (btSize l).factorial *
        (btSize r).factorial = (btSize l + btSize r).factorial := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul_factorial_mul_factorial ha
    have h1 : btNumInc l * btHookProd l = (btSize l).factorial := ihl
    have h2 : btNumInc r * btHookProd r = (btSize r).factorial := ihr
    show btNumInc (.node l r) * btHookProd (.node l r) = (btSize (.node l r)).factorial
    simp only [btNumInc, btHookProd, btSize]
    rw [Nat.factorial_succ, ← hfac, ← h1, ← h2]
    ring

def claim_1 : Prop := ∀ T : BinTree, btNumInc T = (btSize T).factorial / btHookProd T

theorem prove_claim_1 : claim_1 := by
  intro T
  have h := bt_numInc_mul_hookProd T
  rw [← h, mul_comm (btNumInc T) (btHookProd T)]
  exact (Nat.mul_div_right (btNumInc T) (bt_hookProd_pos T)).symm

end Audit.A3721
