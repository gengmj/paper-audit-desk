import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s15

def DistanceRegularCover (n r c : ℕ) : Prop :=
  ∃ X : Type, ∃ G : SimpleGraph X, Nonempty X

def FeasibleCoverParameters (r : ℕ) (δ : ℤ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ |
    p.1 > 0 ∧ p.2 > 0 ∧
    DistanceRegularCover p.1 r p.2 ∧
    δ = (p.1 : ℤ) - (r : ℤ) * (p.2 : ℤ) - 2}

def claim_1 : Prop :=
  ∀ r : ℕ, ∀ δ : ℤ,
    δ ≠ -2 → δ ≠ 0 → δ ≠ 2 →
      Set.Finite (FeasibleCoverParameters r δ)

end Audit.A3528s15
