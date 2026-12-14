import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s12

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
def IsSpanTree {V : Type*} [Fintype V] [DecidableEq V] (T : Finset (V × V)) : Prop :=
  T.card + 1 = Fintype.card V ∧
    ∀ a b, Relation.ReflTransGen (fun x y => (x, y) ∈ T ∨ (y, x) ∈ T) a b
def linEq {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → ℕ) (D₁ D₂ : V → ℤ) : Prop :=
  ∃ f : V → ℤ, D₁ = D₂ + lapInt e f
def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → ℕ),
    GraphHyp e → ∀ (_ : LinearOrder (V × V)) (m : ℕ),
      2 * m = ∑ a, ∑ b, e a b →
      ∃ (TD : V → (V → ℤ) → ℤ → Finset (V × V))
        (DT : V → Finset (V × V) → ℤ → V → ℤ)
        (R₁ : V → (V → ℤ) → ℤ → Finset (V × V))
        (R₂ : V → Finset (V × V) → ℤ → Finset (V × V))
        (Active Passive : Finset (V × V) → V × V → Prop)
        (ex : Finset (V × V) → ℤ),
        (∀ (q : V) (D : V → ℤ) (d : ℤ), IsReduced e q D → ∑ v, D v = d →
          IsSpanTree (TD q D d)) ∧
        (∀ (q : V) (T : Finset (V × V)) (d : ℤ), IsSpanTree T →
          IsReduced e q (DT q T d) ∧ ∑ v, DT q T d v = d) ∧
        (∀ (q : V) (T : Finset (V × V)) (d : ℤ), IsSpanTree T →
          TD q (DT q T d) d = T) ∧
        (∀ (q : V) (D : V → ℤ) (d : ℤ), IsReduced e q D → ∑ v, D v = d →
          DT q (TD q D d) d = D) ∧
        (∀ (q : V) (D : V → ℤ) (d : ℤ), IsReduced e q D → ∑ v, D v = d →
          R₁ q D d = R₂ q (TD q D d) d) ∧
        (∀ (q : V) (D : V → ℤ) (d : ℤ) (edge : V × V),
          IsReduced e q D → ∑ v, D v = d →
            Active (TD q D d) edge ↔ edge ∉ R₁ q D d) ∧
        (∀ (q : V) (D : V → ℤ) (d : ℤ) (edge : V × V),
          IsReduced e q D → ∑ v, D v = d →
            Passive (TD q D d) edge ↔ edge ∈ R₁ q D d ∧ edge ∉ TD q D d) ∧
        (∀ (T : Finset (V × V)), ex T =
          ((Finset.univ : Finset (V × V)) \ Finset.univ).card) ∧
        (∀ (q : V) (T : Finset (V × V)) (d : ℤ), IsSpanTree T →
          (∑ v ∈ Finset.univ \ {q}, DT q T d v) =
            ((m : ℤ) - (Fintype.card V : ℤ) + 1) - ex T ∧
          DT q T d q =
            d - ((m : ℤ) - (Fintype.card V : ℤ) + 1) + ex T)

end Audit.A3560s12
