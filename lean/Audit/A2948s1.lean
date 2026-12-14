import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s1

def inBall (G : Type*) [Group G] (S : Set G) (R : ℕ) (g : G) : Prop :=
  ∃ (l : List G), l.length ≤ R ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g

def isKRSubgroup (G : Type*) [Group G] (S S' : Set G) (K R : ℕ) : Prop :=
  (∀ s ∈ S', inBall G S R s) ∧
  (∀ g : G, inBall G S (K + 1) g →
    ∃ h₁ h₂, inBall G S K h₁ ∧ inBall G S' K h₂ ∧ g = h₁ * h₂)

def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] (S S₁ S₂ : Set G) (K R K₁ R₁ : ℕ),
    isKRSubgroup G S S₁ K R →
    isKRSubgroup G S₁ S₂ K₁ R₁ →
    isKRSubgroup G S S₂ (K * K₁ * (K + R * K₁ + 1)) (R * R₁)

end Audit.A2948s1
