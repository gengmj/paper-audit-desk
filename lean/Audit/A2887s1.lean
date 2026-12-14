import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s1

def totalTwo (d : ℕ) (m : Fin d → Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, ∑ j : Fin d, if i < j then m i j else 0

def claim_1 : Prop :=
  ∀ (d : ℕ) (η δ : ℝ), 0 < d → 0 < δ → η < 2 / 9 →
    ∃ Ct Cd : ℝ, 0 ≤ Ct ∧ 0 ≤ Cd ∧
      ∀ (n : ℕ) (lam : ℕ → ℕ),
        lam (d + 1) = 0 →
        (∀ i : ℕ, 1 ≤ i → i ≤ d → δ * (n : ℝ) ≤ (lam i : ℝ) - (lam (i + 1) : ℝ)) →
        (n : ℝ) > (Cd / δ ^ 2) ^ ((1 : ℝ) / (1 - 3 * η)) →
        ∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
          [NormedAddCommGroup F] [InnerProductSpace ℂ F]
          (vecL : (Fin d → Fin d → ℕ) → E) (vecF : (Fin d → Fin d → ℕ) → F),
          ∃ V : E →ₗᵢ[ℂ] F,
            V (vecL (fun _ _ => 0)) = vecF (fun _ _ => 0) ∧
            ∀ (m : Fin d → Fin d → ℕ),
              (totalTwo d m : ℝ) ≤ (n : ℝ) ^ η →
              ∀ x : E,
                @inner ℂ F _ (vecF m) (V x) =
                  (1 / Real.sqrt (1 + (Ct * (n : ℝ)) ^ ((9 * η - 2) / 12) / δ ^ ((1 : ℝ) / 3))) *
                    @inner ℂ E _ (vecL m) x

end Audit.A2887s1
