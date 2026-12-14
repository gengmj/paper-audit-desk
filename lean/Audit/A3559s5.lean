import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3559s5

def mainQQ (K : Type*) [Field K] (hbar : K) (L : ℕ)
    (wQ : ℕ → ℕ → Polynomial K) : Prop :=
  ∀ a s : ℕ,
    ∃ c : K, c ≠ 0 ∧ ∀ u : K,
      (wQ (a+1) s).eval u * (wQ a (s+1)).eval u =
        c * ((wQ (a+1) (s+1)).eval (u + hbar / 2) * (wQ a s).eval (u - hbar / 2)
           - (wQ (a+1) (s+1)).eval (u - hbar / 2) * (wQ a s).eval (u + hbar / 2))

def boundary_SU2 (K : Type*) [Field K] (L M : ℕ)
    (wQ : ℕ → ℕ → Polynomial K) : Prop :=
  (∀ u : K, (wQ 0 0).eval u = u ^ L) ∧
  (∀ s : ℕ, s ≤ M → ∀ u : K, (wQ 2 s).eval u = 1) ∧
  (∀ s : ℕ, s ≥ M → ∀ u : K, (wQ 1 s).eval u = 1)

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] [CharZero K]
    (L M : ℕ) (hbar : K) (hM : 0 < M) (hL : 0 < L)
    (wQ : ℕ → ℕ → Polynomial K),
    mainQQ K hbar L wQ →
    boundary_SU2 K L M wQ →
    (wQ 1 0).eval (hbar / 2) ^ L - (wQ 1 0).eval (-hbar / 2) ^ L = 0

end Audit.A3559s5
