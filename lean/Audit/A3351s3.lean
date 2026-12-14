import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3351s3

def Seq (q L : Nat) [NeZero q] : Type := Fin L → ZMod q
def Mat (q N L : Nat) [NeZero q] : Type := Fin N → Seq q L
def Fam (q M N L : Nat) [NeZero q] : Type := Fin M → Mat q N L
noncomputable def xi (q : Nat) [NeZero q] : Complex := Complex.exp (2 * Real.pi * Complex.I / (q : Complex))
noncomputable def xiPow (q : Nat) [NeZero q] (e : Int) : Complex := (xi q) ^ e
noncomputable def Rseq (q L : Nat) [NeZero q] (a b : Seq q L) (tau : Int) : Complex :=
  ∑ i : Fin L, if 0 ≤ tau then (if h : i.val + tau.toNat < L then xiPow q (((a i).val : Int) - ((b ⟨i.val + tau.toNat, h⟩).val : Int)) else 0) else (if h : tau.toNat ≤ i.val then xiPow q (((a ⟨i.val - tau.toNat, by have hi := i.isLt; omega⟩).val : Int) - ((b i).val : Int)) else 0)
noncomputable def Rmat (q N L : Nat) [NeZero q] (A B : Mat q N L) (tau : Int) : Complex :=
  ∑ n : Fin N, Rseq q L (A n) (B n) tau
def IsZCCS (q M N L Z : Nat) [NeZero q] (F : Fam q M N L) : Prop :=
  (∀ i : Fin M, Rmat q N L (F i) (F i) 0 = ((N * L : Nat) : Complex)) ∧
  (∀ (i : Fin M) (tau : Int), 1 ≤ |tau| → |tau| ≤ (Z : Int) - 1 → Rmat q N L (F i) (F i) tau = 0) ∧
  (∀ (i j : Fin M) (tau : Int), i ≠ j → |tau| ≤ (Z : Int) - 1 → Rmat q N L (F i) (F j) tau = 0)
def IsOptimal (M N L Z : Nat) : Prop := M = N * (L / Z)
def claim_1 : Prop :=
  ∀ (q M N L Z : Nat) [NeZero q] (F : Fam q M N L),
    IsZCCS q M N L Z F → M ≤ N * (L / Z) ∧ (M = N * (L / Z) → IsOptimal M N L Z)

end Audit.A3351s3
