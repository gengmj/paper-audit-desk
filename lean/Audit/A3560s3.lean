import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s3

def lap_v {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → ℕ) (f : V → ℤ) (v : V) : ℤ :=
  ∑ w, (e v w : ℤ) * (f v - f w)
def GraphHyp {V : Type*} (e : V → V → ℕ) : Prop :=
  (∀ v, e v v = 0) ∧ (∀ a b, e a b = e b a) ∧
    ∀ a b, Relation.ReflTransGen (fun x y => e x y ≠ 0) a b
def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → ℕ),
    GraphHyp e → ∀ f : V → ℤ,
      (∃ a b, f a ≠ f b) →
      (∃ v, (∀ w, f w ≤ f v) ∧ 0 < lap_v e f v) ∧
      (∃ v, (∀ w, f v ≤ f w) ∧ lap_v e f v < 0)

end Audit.A3560s3
