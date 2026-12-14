import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s21

noncomputable def ZLambda {VG VH : Type} [Fintype VG] [Fintype VH] [DecidableEq VG] [DecidableEq VH]
    (AdjG : VG → VG → Prop) (AdjH : VH → VH → Prop) (Lam : VH → ℝ) : ℝ := by
  classical
  exact ∑ f ∈ Finset.univ.filter (fun f : VG → VH => ∀ u v, AdjG u v → AdjH (f u) (f v)), ∏ v, Lam (f v)

def KddAdj (d : ℕ) : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → Prop :=
  fun a b => match a, b with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False

def claim_1 : Prop :=
  ∀ (N d : ℕ) (VG : Type) (VH : Type) [Fintype VG] [DecidableEq VG] [Fintype VH] [DecidableEq VH]
    (G : SimpleGraph VG) (AdjH : VH → VH → Prop) (Lam : VH → ℝ),
    Fintype.card VG = N →
    (∀ v, Nat.card {u // G.Adj v u} = d) →
    (∀ a b, AdjH a b → AdjH b a) →
    (∀ i, 0 < Lam i) →
    ZLambda G.Adj AdjH Lam ≤ (ZLambda (KddAdj d) AdjH Lam) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s21
