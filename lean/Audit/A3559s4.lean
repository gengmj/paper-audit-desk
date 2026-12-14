import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3559s4

def hook_prod (L M : ℕ) : ℚ :=
  (Finset.prod (Finset.range M) (fun j : ℕ => ((L - M - j + 1 : ℕ) : ℚ))) *
  (Finset.prod (Finset.range (L - 2 * M)) (fun j : ℕ => ((L - 2 * M - j : ℕ) : ℚ))) *
  (Finset.prod (Finset.range M) (fun j : ℕ => ((M - j : ℕ) : ℚ)))

def claim_1 : Prop :=
  ∀ (L M : ℕ), 1 ≤ M → M ≤ L → M ≤ L - M →
    ((Nat.choose L M : ℕ) : ℚ) - ((Nat.choose L (M - 1) : ℕ) : ℚ) =
        ((Nat.factorial L : ℕ) : ℚ) / hook_prod L M ∧
      hook_prod L M =
        ((Nat.factorial M : ℕ) : ℚ) * ((Nat.factorial (L - M + 1) : ℕ) : ℚ) /
          ((L - 2 * M + 1 : ℕ) : ℚ)

end Audit.A3559s4
