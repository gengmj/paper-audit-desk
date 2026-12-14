import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3648s2

def FT {p m : ℕ} (v : Fin m → Fin p → ℝ) (T : Finset (Fin m)) (c : Fin m → ℝ) : Fin p → ℝ :=
  fun i => ∑ j ∈ T, c j * v j i

def RIPBound {p m : ℕ} (v : Fin m → Fin p → ℝ) (K : ℕ) (r : ℝ) : Prop :=
  ∀ T : Finset (Fin m), T.card ≤ K →
    ∀ c : Fin m → ℝ,
      (1 - r) * (∑ j ∈ T, (c j) ^ 2) ≤ ∑ i, (FT v T c i) ^ 2 ∧
      (∑ i, (FT v T c i) ^ 2) ≤ (1 + r) * (∑ j ∈ T, (c j) ^ 2)

def claim_1 : Prop :=
  ∀ (p m S : ℕ) (v : Fin m → Fin p → ℝ) (δ : ℕ → ℝ),
    1 ≤ S →
    2 * S ≤ m →
    (∀ K : ℕ, ∀ r : ℝ, RIPBound v K r → δ K ≤ r) →
    RIPBound v (2 * S) (δ (2 * S)) →
    δ (2 * S) < 1 →
    ∀ (T : Finset (Fin m)) (c : Fin m → ℝ),
      T.card ≤ S →
      ∀ (T' : Finset (Fin m)) (c' : Fin m → ℝ),
        T'.card ≤ S →
        FT v T c = FT v T' c' →
        T = T' ∧ ∀ j ∈ T, c j = c' j

end Audit.A3648s2
