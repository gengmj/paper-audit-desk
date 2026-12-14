import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s60

def claim_1 : Prop :=
  ∀ (H1 H3 H3b : ℕ → ℤ) (f3A f3B e23 : ℕ → ℤ),
    ((∀ n : ℕ, H1 n ≡ H3b n [ZMOD 3] ∧ H3 n ≡ 3 * H3b n - 2 * H1 n [ZMOD 27]) ↔
     ((∀ l : ℕ, f3B l ≡ 2 * e23 l [ZMOD 3]) ∧
      (∀ l : ℕ, 4 * f3A l - 12 * f3B l ≡ 9 * e23 l [ZMOD 27])))

end Audit.A2892s60
