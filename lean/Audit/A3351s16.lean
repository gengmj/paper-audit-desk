import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3351s16

noncomputable def xival (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / q)

def seqAt {q L : ℕ} (a : Fin L → ZMod q) (i : ℤ) : ZMod q :=
  if h : 0 ≤ i ∧ i < (L : ℤ) then a ⟨i.toNat, by omega⟩ else 0

noncomputable def corrSeq {q L : ℕ} (a b : Fin L → ZMod q) (τ : ℤ) : ℂ :=
  if 0 ≤ τ ∧ τ ≤ (L : ℤ) - 1 then
    Finset.sum (Finset.range L) (fun i =>
      if (i : ℤ) ≤ (L : ℤ) - 1 - τ then
        (xival q) ^ (seqAt a (i : ℤ) - seqAt b ((i : ℤ) + τ)).val
      else 0)
  else if 1 - (L : ℤ) ≤ τ ∧ τ ≤ -1 then
    Finset.sum (Finset.range L) (fun i =>
      if (i : ℤ) ≤ (L : ℤ) - 1 + τ then
        (xival q) ^ (seqAt a ((i : ℤ) - τ) - seqAt b (i : ℤ)).val
      else 0)
  else 0

noncomputable def corrSet {q N L : ℕ} (A B : Fin N → Fin L → ZMod q) (τ : ℤ) : ℂ :=
  Finset.sum Finset.univ (fun n => corrSeq (A n) (B n) τ)

def IsZCCS {q M N L Z : ℕ} (S : Fin M → Fin N → Fin L → ZMod q) : Prop :=
  (∀ i, corrSet (S i) (S i) 0 = (N : ℂ) * (L : ℂ)) ∧
  (∀ i τ, 1 ≤ |τ| → |τ| ≤ (Z : ℤ) - 1 → corrSet (S i) (S i) τ = 0) ∧
  (∀ i j τ, i ≠ j → |τ| ≤ (Z : ℤ) - 1 → corrSet (S i) (S j) τ = 0)

def IsMOCSS {q M N L : ℕ} (S : Fin M → Fin N → Fin L → ZMod q) : Prop :=
  IsZCCS (Z := L) S

def IsCCC {q M L : ℕ} (S : Fin M → Fin M → Fin L → ZMod q) : Prop :=
  IsMOCSS S

def concatSeq {q L₁ L₂ : ℕ} (a : Fin L₁ → ZMod q) (b : Fin L₂ → ZMod q) :
    Fin (L₁ + L₂) → ZMod q :=
  fun i => if h : i.val < L₁ then a ⟨i.val, h⟩
    else b ⟨i.val - L₁, by have hi := i.isLt; omega⟩

def Cmat {q M L₁ L₂ : ℕ}
    (A : Fin M → Fin M → Fin L₁ → ZMod q)
    (B : Fin M → Fin M → Fin L₂ → ZMod q) (m : Fin M) :
    Fin (2 * M) → Fin (L₁ + L₂) → ZMod q :=
  fun r => if h : r.val < M then
      concatSeq (A m ⟨r.val, h⟩) (B m ⟨r.val, h⟩)
    else
      concatSeq (A m ⟨r.val - M, by have hr := r.isLt; omega⟩)
        (fun i => - B m ⟨r.val - M, by have hr := r.isLt; omega⟩ i)

def claim_1 : Prop :=
  ∀ (q M L₁ L₂ : ℕ)
    (A : Fin M → Fin M → Fin L₁ → ZMod q)
    (B : Fin M → Fin M → Fin L₂ → ZMod q),
    IsCCC A → IsCCC B →
    IsMOCSS (fun m => Cmat A B m)

end Audit.A3351s16
