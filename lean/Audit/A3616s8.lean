import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3616s8

def CvCode (R : Type) (G : Type) [CommRing R] [Group G]
    (v : G → R) : Submodule R (G → R) :=
  Submodule.span R (Set.range (fun x : G => fun y : G => v (x⁻¹ * y)))

def CodesEquivalent (R : Type) (G : Type) [CommRing R] [Group G]
    (C D : Submodule R (G → R)) : Prop :=
  ∃ e : Equiv.Perm G, ∀ x : G → R, x ∈ D ↔ (fun i : G => x (e i)) ∈ C

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [Finite R] [Module.Injective R R]
    (G : Type) [Group G] [Fintype G] (n : ℕ),
    Fintype.card G = n →
    ∀ v w : G → R,
      (∃ h : G, ∀ g : G, w g = v (g * h⁻¹)) →
      CodesEquivalent R G (CvCode R G v) (CvCode R G w)

end Audit.A3616s8
