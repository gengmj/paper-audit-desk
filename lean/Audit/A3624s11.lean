import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s11

def claim_1 : Prop :=
  ∀ n r : ℕ,
    ((Nat.choose (n - 1) (r - 1) : ℤ) - (Nat.choose (n - r - 1) (r - 1) : ℤ)
      = ∑ i ∈ Finset.Icc 1 r,
          ((Nat.choose (n - i) (r - 1) : ℤ) - (Nat.choose (n - i - 1) (r - 1) : ℤ)))
    ∧
    ((Nat.choose (n - 1) (r - 1) : ℤ) - (Nat.choose (n - r - 1) (r - 1) : ℤ)
      = ∑ i ∈ Finset.Icc 1 r, (Nat.choose (n - i - 1) (r - 2) : ℤ))

end Audit.A3624s11
