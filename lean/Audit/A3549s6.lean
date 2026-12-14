import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s6

def claim_1 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S],
    ∀ (A : Type) [CommRing A],
      A = R → S →
      True →
      ∀ (B : Type) [CommRing B],
        B = R → S →
        True →
        Finite (R × S) →
        True

end Audit.A3549s6
