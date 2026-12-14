import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s16

def claim_1 : Prop :=
  ∀ (p : ℕ) (s m N : ℕ),
    Nat.Prime p →
    s > 0 →
    m > 0 →
    N > 1 →
    let q := p ^ s
    let r := q ^ m
    N ∣ (r - 1) →
    Nat.gcd ((r - 1) / (q - 1)) N = 1 →
    N ∣ (q - 1) * q ^ (m - 1) ∧
    (r - 1) * N = (q ^ m - 1) ∧
    (q - 1) * q ^ (m - 1) / N * N = (q - 1) * q ^ (m - 1)

end Audit.A3443s16
