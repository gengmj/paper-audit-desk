import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s5

def IsPullback {B R S C : Type} [CommRing B] [CommRing R] [CommRing S] [CommRing C]
    (f : B →+* R) (g : B →+* S) (u : R →+* C) (v : S →+* C) : Prop :=
  (∀ b : B, u (f b) = v (g b)) ∧ ∀ x s, u x = v s → ∃! b, f b = x ∧ g b = s
def claim_1 : Prop :=
  ∀ (R T A B : Type) [CommRing R] [CommRing T] [CommRing A] [CommRing B] [Algebra R T]
    (hT : IsLocalization (nonZeroDivisors R) T)
    (E : Submodule R T)
    (hMul : ∀ e f : T, e ∈ E → f ∈ E → e * f ∈ E)
    (φ : A →+* T) (ψ : R →+* A) (EA : Ideal A)
    (hφinj : Function.Injective φ) (hψinj : Function.Injective ψ)
    (hψφ : ∀ r : R, φ (ψ r) = algebraMap R T r)
    (hA : ∀ a : A, ∃ (r : R) (e : E), φ a = algebraMap R T r + e.val)
    (hEA : ∀ z : T, (∃ a ∈ EA, φ a = z) ↔ z ∈ E)
    (eMap : B →+* R × A) (heinj : Function.Injective eMap)
    (himage : ∀ p : R × A, (∃ b : B, eMap b = p) ↔ ∃ (r : R) (a : A), (∃ e : E, φ a = algebraMap R T r + e.val) ∧ p = (r, a)),
    let v : R × A →+* R × (A ⧸ EA) := (RingHom.id R).prodMap (Ideal.Quotient.mk EA)
    let u : R →+* R × (A ⧸ EA) := (RingHom.id R).prod ((Ideal.Quotient.mk EA).comp ψ)
    let vp : B →+* R := (RingHom.fst R A).comp eMap
    Function.Surjective v ∧ Function.Injective u ∧
    (∀ p : R × A, (∃ r : R, u r = v p) ↔ ∃ b : B, eMap b = p) ∧
    Function.Surjective vp ∧ Function.Injective eMap ∧
    IsPullback vp eMap u v

end Audit.A3549s5
