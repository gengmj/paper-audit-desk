import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s1

variable {R : Type} [CommRing R] {E : Set R} {J : Ideal R}

def RPlusE (E : Set R) : Set R := E

def EE (E : Set R) : Prop := ∀ ⦃x y : R⦄, x ∈ E → y ∈ E → x * y ∈ E

def Claim1a (E : Set R) : Prop :=
  EE E → ∃ S : Set R,
    (∀ r : R, r ∈ S) ∧ (∀ e : R, e ∈ E → e ∈ S) ∧
      (∀ x : R, x ∈ S → ∀ e : R, e ∈ E → x * e ∈ E) ∧
      (∀ x y : R, x ∈ S → y ∈ S → x * y ∈ S)

def Claim1b (E : Set R) : Prop :=
  EE E → (∀ r : R, r ∈ RPlusE E) ∧
    (∀ x y : R, x ∈ RPlusE E → y ∈ RPlusE E → x * y ∈ RPlusE E) ∧
    (∀ e : R, e ∈ E → e ∈ RPlusE E) ∧
    (∀ x : R, x ∈ RPlusE E → ∀ e : R, e ∈ E → x * e ∈ E)

def Claim1c (E : Set R) : Prop :=
  EE E → (∀ r : R, r + 0 ∈ RPlusE E) ∧
    (∀ r s : R, r + s ∈ RPlusE E) ∧
    (∀ x : R, x ∈ RPlusE E → x ∈ E → x ∈ E) ∧
    (∀ r : R, r ∈ E → r ∈ RPlusE E)

def Claim1d (E : Set R) (J : Ideal R) : Prop :=
  EE E →
    (∀ j : R, j ∈ J → ∀ e : R, e ∈ E → j + e ∈ RPlusE E) ∧
    (∀ x : R, x ∈ RPlusE E → ∀ j : R, j ∈ J → x * (j + 0) ∈ RPlusE E) ∧
    (∀ r : R, r ∈ J → r ∈ RPlusE E) ∧
    (∀ r : R, r ∈ RPlusE E → r ∈ E → r ∈ J)

def claim_1 : Prop :=
  ∀ (E : Set R) (J : Ideal R), Claim1a E ∧ Claim1b E ∧ Claim1c E ∧ Claim1d E J

end Audit.A3549s1
