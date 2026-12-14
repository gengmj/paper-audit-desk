import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s81

def MatQ (n k a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![(a : ℚ), (b : ℚ) / (k : ℚ)], ![(n : ℚ) * (c : ℚ), (d : ℚ)]]

def InQnk (n k C D α β γ r s : ℤ) : Prop :=
  k ∣ n ∧
  0 < (n * α : ℚ) ∧
  0 < (γ : ℚ) / (k : ℚ) ∧
  (β : ℚ) ^ 2 - 4 * ((n * α : ℤ) : ℚ) * ((γ : ℚ) / (k : ℚ)) = (D : ℚ) ∧
  α ≡ γ [ZMOD k] ∧
  IsCoprime r (((n / k) * s : ℤ)) ∧
  ((n * α : ℤ) : ℚ) * (r : ℚ) ^ 2 + (β : ℚ) * (r : ℚ) * ((n * s : ℤ) : ℚ) +
      ((γ : ℚ) / (k : ℚ)) * ((n * s : ℤ) : ℚ) ^ 2 = (C : ℚ)

def Gamma0nk (n k a b c d : ℤ) : Prop :=
  (a : ℚ) * (d : ℚ) - ((b : ℚ) / (k : ℚ)) * ((n : ℚ) * (c : ℚ)) = 1 ∧
  a * c ≡ b * d [ZMOD k]

def IsAutQnk (n k α β γ r s rt st a b c d : ℤ) : Prop :=
  Gamma0nk n k a b c d ∧
  α = α * a ^ 2 + β * a * c + (n / k) * γ * c ^ 2 ∧
  β = 2 * (n / k) * α * a * b + β * (a * d + (n / k) * b * c) + 2 * γ * (n / k) * c * d ∧
  γ = (n / k) * α * b ^ 2 + β * b * d + γ * d ^ 2 ∧
  rt = r * a + (n / k) * s * b ∧
  n * st = n * r * c + n * s * d

def claim_1 : Prop :=
  ∀ (n k C D α β γ r s rt st : ℤ),
    0 < k →
    5 ≤ k →
    k ∣ Int.gcd n 24 →
    Int.gcd (n / k - 1) k = 1 →
    D = 1 - 8 * k →
    D < 0 →
    0 < C →
    InQnk n k C D α β γ r s →
    InQnk n k C D α β γ rt st →
    (∃ a b c d : ℤ, IsAutQnk n k α β γ r s rt st a b c d) ∧
    (∀ a b c d : ℤ, IsAutQnk n k α β γ r s rt st a b c d →
      ∃ t : ℕ, t ≠ 0 ∧ (MatQ n k a b c d) ^ t = 1)

end Audit.A2892s81
