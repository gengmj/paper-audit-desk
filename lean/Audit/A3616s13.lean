import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3616s13

def IsFrobeniusRing (R : Type) [CommRing R] [Finite R] : Prop :=
  Module.Injective R R

def codeOf {R : Type} [CommRing R] {G : Type} [Group G] (α : G → R) : Submodule R (G → R) :=
  Submodule.span R (Set.range fun x y => α (x⁻¹ * y))

def IsSelfDualCode {R : Type} [CommRing R] {G : Type} [Group G] [Fintype G] (α : G → R) : Prop :=
  ∀ v : G → R, v ∈ codeOf α ↔ ∀ w ∈ codeOf α, (∑ i, v i * w i) = 0

def claim_1 : Prop :=
  ∀ (k : ℕ) [NeZero k], 2 < k →
    (MonoidAlgebra.of (ZMod 2) (DihedralGroup k) 1 +
      MonoidAlgebra.of (ZMod 2) (DihedralGroup k)
        (DihedralGroup.sr 0 * DihedralGroup.r 1)) ^ 2 ≠ 0 ∧
    IsSelfDualCode (R := ZMod 2) (G := DihedralGroup k)
      (fun g => (if g = 1 then 1 else 0) +
        (if g = DihedralGroup.sr 0 * DihedralGroup.r 1 then 1 else 0))

end Audit.A3616s13
