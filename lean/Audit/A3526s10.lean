import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s10

def claim_1 : Prop :=
  ∀ (m l t : ℕ) (hmlt : m ≥ t * l) (hl : 0 < l) (ht : 0 < t),
  let all_lsets : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Finset (Fin m))).filter (λ A => A.card = l)
  let matchings : Finset (Finset (Finset (Fin m))) :=
    all_lsets.powerset.filter (λ B => B.card = t ∧
      ∀ A ∈ B, ∀ C ∈ B, A ≠ C → Disjoint A C)
  ∀ (G : Finset (Finset (Fin m))) (hG : ∀ A ∈ G, A.card = l),
  let alpha : ℝ := (G.card : ℝ) / (Nat.choose m l : ℝ)
  let eta (B : Finset (Finset (Fin m))) : ℕ := (B.filter (λ A => A ∈ G)).card
  (matchings.sum (λ B => (eta B : ℝ))) / (matchings.card : ℝ) = alpha * t ∧
  ∀ (β : ℝ) (hβ : 0 < β),
  (matchings.filter (λ B => |(eta B : ℝ) - alpha * t| ≥ β * t)).card / (matchings.card : ℝ) ≤
    2 * alpha * (1 - alpha) / (β^2 * t)

end Audit.A3526s10
