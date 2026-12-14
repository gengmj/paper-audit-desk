import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s10

def BallSet {G : Type*} [AddCommGroup G] (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ n : ℕ, (n : ℝ) ≤ R ∧ ∃ l : List G, l.length = n ∧
    (∀ x ∈ l, x ∈ S) ∧ l.sum = g}

def GenSet {G : Type*} [AddCommGroup G] {D : ℕ} (e : Fin D → G) : Set G :=
  {x | ∃ i, x = e i ∨ x = -e i}

def IsKRSubgroup {G : Type*} [AddCommGroup G] (G' : AddSubgroup G)
    (S' : Set G) (S : Set G) (K R : ℝ) : Prop :=
  S' ⊆ BallSet S R ∧
  ∀ g ∈ BallSet S (K + 1), ∃ a ∈ BallSet S K, ∃ b ∈ BallSet S' K, g = a + b

def IsTorsionFree {G : Type*} [AddCommGroup G] {D' : ℕ}
    (f : Fin D' → G) (T : ℝ) : Prop :=
  ∀ a b : Fin D' → ℤ,
    (∑ i, ((a i).natAbs : ℝ)) ≤ T →
    (∑ i, ((b i).natAbs : ℝ)) ≤ T →
    (∑ i, a i • f i) = (∑ i, b i • f i) →
    a = b

def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (D : ℕ) (e : Fin D → G) (F : ℝ → ℝ),
    (∀ x : ℝ, 0 < x → 0 < F x) →
    1 ≤ D →
    AddSubgroup.closure (GenSet e) = ⊤ →
    ∃ M : ℕ, ∃ C : ℝ,
      1 ≤ M ∧ 0 < C ∧ (M : ℝ) ≤ C * 1 ∧
      ∃ (G' : AddSubgroup G) (S' : Set G) (D' : ℕ) (f : Fin D' → G),
        1 ≤ D' ∧ D' ≤ D ∧
        S' = GenSet f ∧
        AddSubgroup.closure S' = G' ∧
        IsKRSubgroup G' S' (GenSet e) (M : ℝ) 1 ∧
        IsTorsionFree f (F (M : ℝ))

end Audit.A2948s10
