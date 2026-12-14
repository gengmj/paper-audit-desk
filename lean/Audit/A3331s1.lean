import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s1

def claim_1 : Prop :=
  (∀ s : ℂ, 0 < s.re →
    Complex.Gamma s =
      ∫ t in Set.Ici (0 : ℝ), Complex.exp (-(t : ℂ)) * (t : ℂ) ^ (s - 1))
  ∧ (∀ s : ℂ, 0 < s.re → Complex.Gamma (s + 1) = s * Complex.Gamma s)
  ∧ (∀ n : ℕ, 0 < n →
      Complex.Gamma (n : ℂ) = ((Nat.factorial (n - 1) : ℕ) : ℂ))

end Audit.A3331s1
