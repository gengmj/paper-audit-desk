import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s57

inductive Cls3548
  | C5A
  | C15A
  | C15B
deriving DecidableEq

def claim_1 : Prop :=
  ∀ (H : ℕ → Cls3548 → ℤ) (f : Cls3548 → ℕ → ℤ) (R : Type) [CommRing R],
    (∀ n, H n Cls3548.C15A = H n Cls3548.C15B) ∧
    (∀ n, H n Cls3548.C5A ≡ H n Cls3548.C15A [ZMOD 5]) ∧
    (∀ l, f Cls3548.C5A l ≡ 4 * f Cls3548.C15A l [ZMOD 3]) ∧
    (∀ l, f Cls3548.C15A l = f Cls3548.C15B l) ∧
    (∀ (n : ℕ) (a b : R),
      ∃ r : R, ((b : R) * (H n Cls3548.C5A : R) + (a - b : R) * (H n Cls3548.C15A : R) + (-a : R) * (H n Cls3548.C15B : R)) = 3 * r)

end Audit.A2892s57
