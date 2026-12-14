import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s9

noncomputable def claim_1 : Prop :=
  ∀ (m p : ℕ) (_hm : 2 ≤ m) (_hp : 1 ≤ p),
    ∀ (A Q : Matrix (Fin m ⊕ Fin p) (Fin m ⊕ Fin p) ℝ),
      (Matrix.transpose A = A ∧ Matrix.transpose Q = Q ∧ (∀ i j, 0 ≤ A i j) ∧
        (∀ s : Finset (Fin m ⊕ Fin p), s.Nonempty → s ≠ Finset.univ → ∃ i ∈ s, ∃ j ∉ s, A i j ≠ 0) ∧
        (∀ i j, i ≠ j → Q i j = -A i j) ∧ (∀ i, Q i i = ∑ j, A i j)) →
      ∀ (Qred : Matrix (Fin m) (Fin m) ℝ) (QintInv : Matrix (Fin p) (Fin p) ℝ),
        QintInv * Matrix.submatrix Q Sum.inr Sum.inr = 1 →
        Qred = Matrix.submatrix Q Sum.inl Sum.inl - Matrix.submatrix Q Sum.inl Sum.inr * QintInv * Matrix.submatrix Q Sum.inr Sum.inl →
        ∀ (Qhat : Matrix ((Fin m ⊕ Fin p) ⊕ Unit) ((Fin m ⊕ Fin p) ⊕ Unit) ℝ),
          Qhat = Matrix.fromBlocks Q (Matrix.of fun i _ => -A i i) (Matrix.of fun _ i => -A i i) (Matrix.of fun _ _ => ∑ i, A i i) →
          ∀ (L : Matrix (Fin m ⊕ Fin p) (Fin m ⊕ Fin p) ℝ),
            L = Q - Matrix.diagonal (fun i => A i i) →
            ∀ (Qpinv Qredpinv Qhatpinv Lpinv Qinv : Matrix (Fin m ⊕ Fin p) (Fin m ⊕ Fin p) ℝ),
              ∀ (Qredpinv' : Matrix (Fin m) (Fin m) ℝ) (Qhatpinv' : Matrix ((Fin m ⊕ Fin p) ⊕ Unit) ((Fin m ⊕ Fin p) ⊕ Unit) ℝ),
                Qinv * Q = 1 →
                ∀ (R Rbar : Matrix (Fin m ⊕ Fin p) (Fin m ⊕ Fin p) ℝ),
                  (∀ a b, R a b = ∑ x, (((fun y => if y = a then (1 : ℝ) else 0) x - (fun y => if y = b then (1 : ℝ) else 0) x) * (∑ y, Qpinv x y * (((fun z => if z = a then (1 : ℝ) else 0) y - (fun z => if z = b then (1 : ℝ) else 0) y))))) →
                  (∀ a b, Rbar a b = ∑ x, (((fun y => if y = a then (1 : ℝ) else 0) x - (fun y => if y = b then (1 : ℝ) else 0) x) * (∑ y, Lpinv x y * (((fun z => if z = a then (1 : ℝ) else 0) y - (fun z => if z = b then (1 : ℝ) else 0) y))))) →
                  ((∀ i j : Fin m, R (Sum.inl i) (Sum.inl j) = (∑ x, (((fun y => if y = Sum.inl i then (1 : ℝ) else 0) x - (fun y => if y = Sum.inl j then (1 : ℝ) else 0) x) * (∑ y, Qpinv x y * (((fun z => if z = Sum.inl i then (1 : ℝ) else 0) y - (fun z => if z = Sum.inl j then (1 : ℝ) else 0) y))))) ∧ R (Sum.inl i) (Sum.inl j) = (∑ x, (((fun y => if y = i then (1 : ℝ) else 0) x - (fun y => if y = j then (1 : ℝ) else 0) x) * (∑ y, Qredpinv' x y * (((fun z => if z = i then (1 : ℝ) else 0) y - (fun z => if z = j then (1 : ℝ) else 0) y)))))) ∧
                   ((∃ i, 0 < A i i) → ∀ a b, R a b = (∑ x, (((fun y => if y = a then (1 : ℝ) else 0) x - (fun y => if y = b then (1 : ℝ) else 0) x) * (∑ y, Qinv x y * (((fun z => if z = a then (1 : ℝ) else 0) y - (fun z => if z = b then (1 : ℝ) else 0) y))))) ∧ R a b = (∑ x, (((fun y => if y = Sum.inl a then (1 : ℝ) else 0) x - (fun y => if y = Sum.inl b then (1 : ℝ) else 0) x) * (∑ y, Qhatpinv' x y * (((fun z => if z = Sum.inl a then (1 : ℝ) else 0) y - (fun z => if z = Sum.inl b then (1 : ℝ) else 0) y)))))) ∧
                   ((∃ i, 0 < A i i) → ∀ a b, R a b ≤ Rbar a b))

end Audit.A3629s9
