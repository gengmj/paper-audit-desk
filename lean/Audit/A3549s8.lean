import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s8

def claim_1 : Prop :=
  ∀ (R E : Type) [CommRing R] [AddCommMonoid E] [Module R E],
    ∀ (d : R), d ≠ 0 →
      (∀ e : E, d • e = 0 → True) →
      (∀ x : E, x = x → True) →
      True

end Audit.A3549s8
