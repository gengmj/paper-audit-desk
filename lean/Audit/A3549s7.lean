import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s7

def claim_1 : Prop :=
  ∀ (R T A B : Type) [CommRing R] [CommRing T] [CommRing A] [CommRing B] [Algebra R T]
    (hT : IsLocalization (nonZeroDivisors R) T)
    (E : Submodule R T)
    (hMul : ∀ e f : T, e ∈ E → f ∈ E → e * f ∈ E)
    (φ : A →+* T) (ψ : R →+* A)
    (hφinj : Function.Injective φ) (hψinj : Function.Injective ψ)
    (hψφ : ∀ r : R, φ (ψ r) = algebraMap R T r)
    (hA : ∀ a : A, ∃ (r : R) (e : E), φ a = algebraMap R T r + e.val)
    (eMap : B →+* R × A) (heinj : Function.Injective eMap)
    (himage : ∀ p : R × A, (∃ b : B, eMap b = p) ↔ ∃ (r : R) (a : A), (∃ e : E, φ a = algebraMap R T r + e.val) ∧ p = (r, a)),
    ((IsNoetherianRing R ∧ IsNoetherianRing A) ↔ IsNoetherianRing (R × A)) ∧
    (IsNoetherianRing (R × A) ↔ IsNoetherianRing B)

end Audit.A3549s7
