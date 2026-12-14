import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s92

def in_Gamma0_nh (n h : ℕ) (A : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  ∃ a b c d : ℤ,
    A 0 0 = (a : ℚ) ∧ A 0 1 = (b : ℚ) / (h : ℚ) ∧
    A 1 0 = (n : ℚ) * (c : ℚ) ∧ A 1 1 = (d : ℚ) ∧
    (a : ℚ) * (d : ℚ) - ((n : ℚ) / (h : ℚ)) * (b : ℚ) * (c : ℚ) = 1

def in_Gamma0_n_h (n h : ℕ) (A : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  in_Gamma0_nh n h A ∧
  ∃ a b c d : ℤ,
    A 0 0 = (a : ℚ) ∧ A 0 1 = (b : ℚ) / (h : ℚ) ∧
    A 1 0 = (n : ℚ) * (c : ℚ) ∧ A 1 1 = (d : ℚ) ∧
    (a : ℚ) * (d : ℚ) - ((n : ℚ) / (h : ℚ)) * (b : ℚ) * (c : ℚ) = 1 ∧
    (a * c : ℤ) ≡ (b * d : ℤ) [ZMOD (h : ℤ)]

def in_Gamma0 (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  ∃ a b c d : ℤ,
    A 0 0 = (a : ℚ) ∧ A 0 1 = (b : ℚ) ∧
    A 1 0 = (c : ℚ) ∧ A 1 1 = (d : ℚ) ∧
    (a : ℤ) * d - b * c = 1 ∧ (N : ℤ) ∣ c

def claim_1 : Prop :=
  ∃ (reps : Finset (Matrix (Fin 2) (Fin 2) ℚ)),
    reps.card = 12 ∧
    (∀ x ∈ reps, in_Gamma0_n_h 24 12 x) ∧
    (∀ x y, x ∈ reps → y ∈ reps → x ≠ y →
      ¬ in_Gamma0 288 (x⁻¹ * y)) ∧
    (∀ g, in_Gamma0_n_h 24 12 g → ∃ x ∈ reps, in_Gamma0 288 (x⁻¹ * g))

end Audit.A2892s92
