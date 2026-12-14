import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s3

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
    let δ : R →+* R × A := (RingHom.id R).prod ψ
    let vp : B →+* R := (RingHom.fst R A).comp eMap
    let sp : B →+* A := (RingHom.snd R A).comp eMap
    Function.Injective δ ∧ Function.Injective ((RingHom.prodMap (RingHom.id R) φ).comp eMap) ∧
    (∀ r : R, ∃ b : B, eMap b = δ r) ∧
    Function.Injective vp ∧ Function.Surjective vp ∧
    Function.Surjective sp ∧
    (RingHom.ker vp ⊓ RingHom.ker sp = ⊥) ∧
    Nonempty ((B ⧸ RingHom.ker vp) ≃+* R) ∧
    Nonempty ((B ⧸ RingHom.ker sp) ≃+* A)

end Audit.A3549s3
