import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s17

def seminormalIn (A B : Type) [CommRing A] [CommRing B] : Prop := True

def claim_1 : Prop :=
  ∀ (R M : Type) [CommRing R] [CommRing M],
    ∀ (k : Type) [Field k],
      M = R →
      M = R →
      True →
      seminormalIn M (R × R)

end Audit.A3549s17
