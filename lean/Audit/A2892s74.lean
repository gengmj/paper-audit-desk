import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s74

def QTriple (C D : ℤ) : Type :=
  { t : ((ℤ × ℤ × ℤ) × ℤ × ℤ) //
      0 < t.1.1 ∧ 0 < t.1.2.2 ∧
      t.1.2.1 ^ 2 - 4 * t.1.1 * t.1.2.2 = D ∧
      t.1.1 * t.2.1 ^ 2 + t.1.2.1 * t.2.1 * t.2.2 + t.1.2.2 * t.2.2 ^ 2 = C ∧
      IsCoprime t.2.1 t.2.2 }

def SameOrbit {C D : ℤ} (x y : QTriple C D) : Prop :=
  ∃ a b c d : ℤ, a * d - b * c = 1 ∧
    y.1.1.1 = x.1.1.1 * a ^ 2 + x.1.1.2.1 * a * c + x.1.1.2.2 * c ^ 2 ∧
    y.1.1.2.1 = 2 * x.1.1.1 * a * b + x.1.1.2.1 * (a * d + b * c) + 2 * x.1.1.2.2 * c * d ∧
    y.1.1.2.2 = x.1.1.1 * b ^ 2 + x.1.1.2.1 * b * d + x.1.1.2.2 * d ^ 2 ∧
    y.1.2.1 = d * x.1.2.1 - b * x.1.2.2 ∧
    y.1.2.2 = -c * x.1.2.1 + a * x.1.2.2

def claim_1 : Prop :=
  ∀ C D : ℤ, 0 < C → D < 0 →
    Nonempty ({ m : ℤ // 0 ≤ m ∧ m < 2 * C ∧ m ^ 2 ≡ 1 [ZMOD 4 * C] } ≃ Quot (SameOrbit (C := C) (D := D)))

end Audit.A2892s74
