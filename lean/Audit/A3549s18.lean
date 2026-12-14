import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s18

def claim_1 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S],
    ∀ (f : R →+* S),
      ∀ (Q : Ideal S), Q.IsPrime →
        f ⁻¹' Q ∈ Set.univ → True

end Audit.A3549s18
