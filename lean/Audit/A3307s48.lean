import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s48

structure FolnerData (G : Type*) where
  sets : Nat → Set G
  finiteNonempty : ∀ n, (sets n).Finite ∧ (sets n).Nonempty
  twoSided : Prop
  seminorm : (G → ℂ) → ℝ

def Amenable (G : Type*) [Group G] : Prop :=
  True

def BesicovitchL2 (G : Type*) (Φ : FolnerData G) (f : G → ℂ) : Prop :=
  ∃ r : ℝ, Φ.seminorm f = r

def RightShift (G : Type*) [Group G] (g : G) (f : G → ℂ) : G → ℂ :=
  fun h => f (h * g)

def CompactAlong (G : Type*) [Group G] (Φ : FolnerData G) (f : G → ℂ) : Prop :=
  ∀ ε > 0, ∃ F : Finset G, F.Nonempty ∧
    ∀ g : G, ∃ h ∈ F, Φ.seminorm (RightShift G g f - RightShift G h f) < ε

structure Bohr0Set (G : Type*) where
  set : Set G
  isBohr0 : Prop

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (Φ : FolnerData G),
    Φ.twoSided → Amenable G →
    ∀ f : G → ℂ, BesicovitchL2 G Φ f → CompactAlong G Φ f →
      ∀ ε > 0, ∃ B : Bohr0Set G,
        B.isBohr0 ∧
        B.set ⊆ {g : G | Φ.seminorm (RightShift G g f - f) < ε}

end Audit.A3307s48
