import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s8

def outdeg {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → ℕ) (A : Finset V) (v : V) : ℕ :=
  ∑ w ∈ Finset.univ \ A, e v w
def lapInt {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → ℕ) (f : V → ℤ) : V → ℤ :=
  fun v => ∑ w, (e v w : ℤ) * (f v - f w)
def GraphHyp {V : Type*} (e : V → V → ℕ) : Prop :=
  (∀ v, e v v = 0) ∧ (∀ a b, e a b = e b a) ∧
    ∀ a b, Relation.ReflTransGen (fun x y => e x y ≠ 0) a b
def IsReduced {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → ℕ) (q : V) (D : V → ℤ) : Prop :=
  (∀ v, v ≠ q → 0 ≤ D v) ∧
    ∀ A : Finset V, A.Nonempty → (∀ v ∈ A, v ≠ q) →
      ∃ v ∈ A, D v < (outdeg e A v : ℤ)
def linEq {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → ℕ) (D₁ D₂ : V → ℤ) : Prop :=
  ∃ f : V → ℤ, D₁ = D₂ + lapInt e f
def inAbs {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → ℕ) (q : V)
    (D E : V → ℤ) : Prop :=
  linEq e E D ∧ ∀ v, v ≠ q → 0 ≤ E v
def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → ℕ),
    GraphHyp e → ∀ (q : V) (D E : V → ℤ) (f : V → ℤ),
      IsReduced e q D → linEq e E D → D = E + lapInt e f →
      ((inAbs e q D E → ∀ v, f v ≤ f q) ∧
       ∀ g : V → ℤ, inAbs e q D (E + lapInt e g) →
         ∀ v, f v - f q ≤ g v - g q)

end Audit.A3560s8
