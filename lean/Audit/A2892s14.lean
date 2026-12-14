import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s14

def Trip := ℤ × ℤ × ℤ × ℤ × ℤ

def Qn (n C D : ℤ) (x : Trip) : Prop :=
  0 < n * x.1 ∧ 0 < x.2.2.1 ∧
  x.2.1 ^ 2 - 4 * (n * x.1) * x.2.2.1 = D ∧
  (n * x.1) * x.2.2.2.1 ^ 2 + x.2.1 * x.2.2.2.1 * (n * x.2.2.2.2) +
    x.2.2.1 * (n * x.2.2.2.2) ^ 2 = n * C ∧
  Int.gcd x.2.2.2.1 (n * x.2.2.2.2) = 1

def Qnh (n h C D : ℤ) (x : Trip) : Prop :=
  0 < n * x.1 ∧ 0 < x.2.2.1 * h ∧
  h * x.2.1 ^ 2 - 4 * (n * x.1) * x.2.2.1 = h * D ∧
  x.2.2.1 ≡ x.1 [ZMOD h] ∧
  h * ((n / h) * x.1 * x.2.2.2.1 ^ 2 +
    x.2.1 * x.2.2.2.1 * ((n / h) * x.2.2.2.2) +
    x.2.2.1 * ((n / h) * x.2.2.2.2) ^ 2) = C ∧
  Int.gcd x.2.2.2.1 ((n / h) * x.2.2.2.2) = 1

def transA (n : ℤ) (x : Trip) (a b c d : ℤ) : Trip :=
  (x.1 * a ^ 2 + x.2.1 * a * (c / n) + x.2.2.1 * n * (c / n) ^ 2,
   2 * (n * x.1) * a * b + x.2.1 * (a * d + b * c) + 2 * x.2.2.1 * c * d,
   (n * x.1) * b ^ 2 + x.2.1 * b * d + x.2.2.1 * d ^ 2,
   d * x.2.2.2.1 - b * (n * x.2.2.2.2),
   (-c * x.2.2.2.1 + a * (n * x.2.2.2.2)) / n)

def orbitA (n : ℤ) (x : Trip) : Set Trip :=
  {y | ∃ a b c d : ℤ, a * d - b * c = 1 ∧ n ∣ c ∧ transA n x a b c d = y}

def transB (n h : ℤ) (x : Trip) (a b c d : ℤ) : Trip :=
  (x.1 * a ^ 2 + x.2.1 * a * c + (n / h) * x.2.2.1 * c ^ 2,
   2 * (n / h) * x.1 * a * b + x.2.1 * (a * d + (n / h) * b * c) +
     2 * x.2.2.1 * (n / h) * c * d,
   (n / h) * x.1 * b ^ 2 + x.2.1 * b * d + x.2.2.1 * d ^ 2,
   x.2.2.2.1 * a + (n / h) * x.2.2.2.2 * b,
   x.2.2.2.1 * c + x.2.2.2.2 * d)

def orbitB (n h : ℤ) (x : Trip) : Set Trip :=
  {y | ∃ a b c d : ℤ, a * d - (n / h) * b * c = 1 ∧
    a * c ≡ b * d [ZMOD h] ∧ transB n h x a b c d = y}

def claim_1 : Prop :=
  ∀ n D C : ℤ, 1 ≤ n → D < 0 → 0 < C →
    (Nonempty ({m : ℤ // 0 ≤ m ∧ m < 2 * n * C ∧
        m ^ 2 ≡ D [ZMOD 4 * n * C]} ≃
      {O : Set Trip // ∃ x : Trip, Qn n C D x ∧ O = orbitA n x}) ∧
    ∀ h : ℤ, h ∣ n → h ∣ (24 : ℤ) →
      Int.gcd ((n / h) - 1) h = 1 →
      Nonempty ({m : ℤ // 0 ≤ m ∧ m < 2 * n * C ∧
          m ^ 2 ≡ D + 4 * C ^ 2 * (n / h) [ZMOD 4 * n * C]} ≃
        {O : Set Trip // ∃ x : Trip, Qnh n h C D x ∧ O = orbitB n h x}))

end Audit.A2892s14
