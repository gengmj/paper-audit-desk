import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3336s96

def RipsComplex {Γ : Type*} [PseudoMetricSpace Γ] (d : ℝ) (S : Set Γ) :
    Set (Finset Γ) :=
  {s | (∀ x ∈ s, x ∈ S) ∧ ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d}
def RipsFamily {Γ : Type*} [PseudoMetricSpace Γ] (d : ℝ) (𝒞 : Set (Set Γ)) :
    Set (Finset Γ) :=
  ⋃ C ∈ 𝒞, RipsComplex d C
def DisjointFamilyDist {Γ : Type*} [PseudoMetricSpace Γ] (r : ℝ)
    (𝒞 : Set (Set Γ)) : Prop :=
  ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ≠ D → ∀ x ∈ C, ∀ y ∈ D, r ≤ dist x y
def claim_1 : Prop :=
  ∀ {Γ : Type*} [PseudoMetricSpace Γ] (d : ℝ) (𝒞 : Set (Set Γ)),
    DisjointFamilyDist d 𝒞 →
    RipsFamily d 𝒞 = ⋃ C ∈ 𝒞, RipsComplex d C ∧
    RipsFamily d 𝒞 = RipsComplex d (⋃₀ 𝒞)

end Audit.A3336s96
