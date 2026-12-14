import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s10

def claim_1 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (ι : R →+* S) (E : Ideal S)
    (RE : Subring (R × S)),
    (∀ p : R × S, p ∈ RE ↔ ∃ r : R, ∃ e : S, e ∈ E ∧ p = (r, ι r + e)) →
    (∀ s : S, ∃ r : R, ∃ e : S, e ∈ E ∧ s = ι r + e) →
    Function.Injective ι →
    ∀ (d : R →+* RE), (∀ r : R, (d r).1 = (r, ι r)) →
    ∀ J : Ideal R,
      let vp : RE →+* R := (RingHom.fst R S).comp RE.subtype
      let up : RE →+* R × S := RE.subtype
      let J1 : Ideal RE := Ideal.comap vp J
      let J2 : Ideal RE := Ideal.comap up (Ideal.prod J (Ideal.map ι J))
      let J0 : Ideal RE := Ideal.map d J
      (J1 = Ideal.comap up (Ideal.prod J ⊤) ∧
        J1 = Ideal.comap up (Ideal.prod J (Ideal.map ι J ⊔ E)) ∧
        (∀ z : RE, z ∈ J1 ↔ ∃ j : R, j ∈ J ∧ ∃ e : S, e ∈ E ∧ z.1 = (j, ι j + e))) ∧
      (∀ z : RE, z ∈ J0 ↔ ∃ j : R, j ∈ J ∧ ∃ α : S, α ∈ Ideal.map ι J * E ∧ z.1 = (j, ι j + α)) ∧
      (J1 ⊓ J2 = Ideal.comap up (Ideal.prod J (Ideal.map ι J))) ∧
      (J0 ≤ J1 ⊓ J2)

end Audit.A3549s10
