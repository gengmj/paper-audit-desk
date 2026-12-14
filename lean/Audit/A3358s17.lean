import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s17

def LocallyFixedOn {n m : ℕ} (A : ℕ → (Fin n → ℝ) → Finset (Fin m)) (G : Set (Fin n → ℝ)) (k : ℕ) : Prop :=
  ∀ y ∈ G, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ y ∈ U ∧ U ⊆ G ∧ ∀ z ∈ U, A k z = A k y ∧ A (k + 1) z = A (k + 1) y

def LocallyLinearOn {n : ℕ} (mu : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (G : Set (Fin n → ℝ)) (k : ℕ) : Prop :=
  ∀ y ∈ G, ∃ U : Set (Fin n → ℝ), ∃ M : Matrix (Fin n) (Fin n) ℝ, IsOpen U ∧ y ∈ U ∧ U ⊆ G ∧ ∀ z ∈ U, mu k z = M.mulVec z

def claim_1 : Prop :=
  ∀ (n m : ℕ) (x : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (A : ℕ → (Fin n → ℝ) → Finset (Fin m)) (mu : ℕ → (Fin n → ℝ) → (Fin n → ℝ)),
    LinearIndependent ℝ x →
    (∀ j : Fin m, ∑ i : Fin n, x j i = 0) →
    (∀ j : Fin m, ∑ i : Fin n, (x j i) ^ 2 = 1) →
    ∑ i : Fin n, y i = 0 →
    ∀ k : ℕ, 0 ≤ k → k ≤ m →
      ∃ G : ℕ → Set (Fin n → ℝ),
        (∀ t : ℕ, 0 ≤ t → t ≤ m →
          IsOpen (G t) ∧
          MeasureTheory.volume (G t)ᶜ = 0 ∧
          LocallyFixedOn A (G t) t ∧
          (∀ z ∈ G t, A t z ⊆ A (t + 1) z ∧ ((A (t + 1) z) \ (A t z)).card = 1) ∧
          LocallyLinearOn mu (G t) t) ∧
        ∀ a b : ℕ, a ≤ b → b ≤ m → G b ⊆ G a

end Audit.A3358s17
