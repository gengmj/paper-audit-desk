import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s10

def claim_1 : Prop :=
  ∀ (n r : ℕ) (x : ℕ) (A : Finset ℕ),
    n ≥ r → r ≥ 1 →
    A ⊆ Finset.range n → A.card = r → x ∈ Finset.range n → x ∉ A →
    (Finset.filter (fun B => x ∈ B ∧ B ∩ A = ∅) (Finset.powersetCard r (Finset.range n))).card = Nat.choose (n - r - 1) (r - 1)

end Audit.A3624s10
