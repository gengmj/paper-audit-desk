import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s16

def claim_1 : Prop :=
  ∀ (n r : ℕ) (A : Finset (Finset (Fin n))),
    n ≥ r → r ≥ 2 →
    (∀ a ∈ A, a.card = r) →
    (∑ x : Fin n, (A.filter (fun a => x ∈ a)).card) = r * A.card

end Audit.A3624s16
