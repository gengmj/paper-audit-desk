import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3591s16

noncomputable def degreeOf {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (i : ι) : ℝ :=
  ∑ j, if A i j = 0 then 0 else 1

noncomputable def lapOf {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (degreeOf A) - A

def spectrumEnum {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (e : ι → ℝ) : Prop :=
  (∏ j, (Polynomial.X - Polynomial.C (e j))) = M.charpoly

def kronTerm {ν : ℕ} {n : Fin ν → ℕ} (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (t : Fin ν) :
    Matrix (Π i, Fin (n i)) (Π i, Fin (n i)) ℝ :=
  fun x y => if ∀ j, j ≠ t → x j = y j then M t (x t) (y t) else 0

def claim_1 : Prop :=
  ∀ (ν : ℕ) (n : Fin ν → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (e : ∀ i, Fin (n i) → ℝ),
    (∀ i a b, A i a b = A i b a) →
    (∀ i a, A i a a = 0) →
    (∀ i a b, A i a b = -1 ∨ A i a b = 0 ∨ A i a b = 1) →
    (∀ i, spectrumEnum (lapOf (A i)) (e i)) →
    ∃ eProd : (Π i, Fin (n i)) → ℝ,
      spectrumEnum (lapOf (∑ t, kronTerm A t)) eProd ∧
      lapOf (∑ t, kronTerm A t) = ∑ t, kronTerm (fun i => lapOf (A i)) t ∧
      ∀ j, eProd j = ∑ i, e i (j i)

end Audit.A3591s16
