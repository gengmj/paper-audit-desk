import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s61

def claim_1 : Prop :=
  let vecs : List (Fin 7 → ℤ) :=
    [fun _ => 1,
     fun i => match i with
       | 0 => -22 | 1 => -6 | 2 => 2 | 3 => 2 | 4 => -2 | 5 => 2 | _ => 0,
     fun i => match i with
       | 0 => 44 | 1 => 12 | 2 => 28 | 3 => 4 | 4 => 4 | _ => 0,
     fun i => match i with
       | 0 => -24 | 1 => 8 | 2 => 24 | 3 => 8 | _ => 0,
     fun i => match i with
       | 0 => -208 | 1 => -16 | 2 => 16 | _ => 0,
     fun i => match i with
       | 0 => 448 | 1 => 64 | _ => 0]
  ∀ (H : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ)
    (f4C f8A f4B f4A f2B f2A E2 : ℤ → ℤ)
    (Γ₀₁₆_mod : (ℤ → ℤ) → Prop),
    (Γ₀₁₆_mod f4C ∧ Γ₀₁₆_mod f8A ∧ Γ₀₁₆_mod f4B ∧ Γ₀₁₆_mod f4A ∧
     Γ₀₁₆_mod f2B ∧ Γ₀₁₆_mod f2A ∧ Γ₀₁₆_mod E2) →
    ((∀ n : ℕ, 1 ≤ n →
      H n 0 0 0 2 4 5 ≡ H n 0 0 0 0 0 6 [ZMOD 2]) ∧
     (∀ n : ℕ, 1 ≤ n →
      H n 0 1 0 0 0 6 ≡ 2 * H n 0 0 0 0 0 6 - H n 0 0 0 2 4 5 [ZMOD 4]) ∧
     (∀ n : ℕ, 1 ≤ n →
      H n 0 0 3 0 0 6 ≡ H n 0 1 0 0 0 6 + 2 * H n 0 0 0 2 4 5
                         - 2 * H n 0 0 0 0 0 6 [ZMOD 8]) ∧
     (∀ n : ℕ, 1 ≤ n →
      H n 0 0 0 4 0 6 ≡ 3 * H n 0 0 3 0 0 6 + 4 * H n 0 1 0 0 0 6
                         + 2 * H n 0 0 0 2 4 5 + 8 * H n 0 0 0 0 0 6 [ZMOD 16]) ∧
     (∀ n : ℕ, 1 ≤ n →
      H n 0 0 0 0 5 6 ≡ -(H n 0 0 0 4 0 6) + 4 * H n 0 0 3 0 0 6
                         + 6 * H n 0 1 0 0 0 6 - 8 * H n 0 0 0 0 0 6 [ZMOD 64]) ∧
     (∀ n : ℕ, 1 ≤ n →
      H n 0 0 0 0 0 6 ≡ 7 * H n 0 0 0 0 5 6 - 6 * H n 0 0 0 4 0 6
                         + 8 * H n 0 0 3 0 0 6 + 24 * H n 0 1 0 0 0 6
                         + 32 * H n 0 0 0 2 4 5 - 64 * H n 0 0 0 0 0 6 [ZMOD 1024])) ↔
    ((∀ l : ℕ, 1 ≤ l →
      2 * f4C l ≡ 2 * f8A l + E2 l [ZMOD 4]) ∧
     (∀ l : ℕ, 1 ≤ l →
      f4B l ≡ 2 * f8A l - f4C l [ZMOD 4]) ∧
     (∀ l : ℕ, 1 ≤ l →
      f4A l ≡ f4B l + 2 * f4C l - 2 * f8A l [ZMOD 8]) ∧
     (∀ l : ℕ, 1 ≤ l →
      f2B l ≡ 3 * f4A l + 4 * f4B l + 2 * f4C l + 8 * f8A l
              + 8 * E2 l [ZMOD 16]) ∧
     (∀ l : ℕ, 1 ≤ l →
      f2A l ≡ -f2B l + 4 * f4A l + 6 * f4B l - 8 * f8A l [ZMOD 64]) ∧
     (∀ l : ℕ, 1 ≤ l →
      7 * f2A l - 6 * f2B l + 8 * f4A l + 24 * f4B l + 32 * f4C l
      - 64 * f8A l ≡ 0 [ZMOD 1024]))

end Audit.A2892s61
