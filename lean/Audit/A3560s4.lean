import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s4

def outdeg {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → ℕ) (A : Finset V) (v : V) : ℕ :=
  ∑ w ∈ Finset.univ \ A, e v w
def lapInt {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → ℕ) (f : V → ℤ) : V → ℤ :=
  fun v => ∑ w, (e v w : ℤ) * (f v - f w)
def chiInt {V : Type*} [DecidableEq V] (A : Finset V) : V → ℤ :=
  fun v => if v ∈ A then 1 else 0
def GraphHyp {V : Type*} (e : V → V → ℕ) : Prop :=
  (∀ v, e v v = 0) ∧ (∀ a b, e a b = e b a) ∧
    ∀ a b, Relation.ReflTransGen (fun x y => e x y ≠ 0) a b
def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → ℕ),
    GraphHyp e → ∀ (Eq : (V → ℤ) → ℚ) (q : V) (D E : V → ℤ) (f : V → ℤ),
      (E = D + lapInt e f →
        Eq E = Eq D + (∑ v, ((D + E) v : ℚ) * (f v : ℚ)) -
          2 * ((∑ v, E v : ℤ) : ℚ) * (f q : ℚ)) ∧
      ∀ A : Finset V, (∀ v ∈ A, v ≠ q) →
        (E = D - lapInt e (chiInt A) →
          Eq E = Eq D - ∑ v ∈ A, ((D + E) v : ℚ)) ∧
        ((E = D - lapInt e (chiInt A) ∧ (∀ v ∈ A, 0 ≤ E v)) →
          Eq E ≤ Eq D -
            ((∑ v ∈ A, outdeg e A v : ℕ) : ℚ))

end Audit.A3560s4
