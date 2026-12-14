import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s4

def DomainRing (A : Type) [CommRing A] : Prop := Nontrivial A ∧ NoZeroDivisors A
def ReducedRing (A : Type) [CommRing A] : Prop := ∀ x : A, IsNilpotent x → x = 0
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
    let vp : B →+* R := (RingHom.fst R A).comp eMap
    let sp : B →+* A := (RingHom.snd R A).comp eMap
    (DomainRing R ↔ DomainRing A) ∧
    (DomainRing A ↔ (RingHom.ker vp).IsPrime) ∧
    ((RingHom.ker vp).IsPrime ↔ (RingHom.ker sp).IsPrime) ∧
    ((RingHom.ker sp).IsPrime ↔ (ReducedRing B ∧ (RingHom.ker vp).IsPrime ∧ (RingHom.ker sp).IsPrime))

end Audit.A3549s4
