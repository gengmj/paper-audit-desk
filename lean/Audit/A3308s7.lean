import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3308s7

noncomputable def gFun (m n : ℕ) (α : Fin m → ℝ) (β : Fin n → ℝ) (lam : Fin m → Fin n → ℝ) (t : ℝ) : ℝ :=
  (∏ i, Real.Gamma (α i * t + 1)) * (∏ j, Real.Gamma (β j * t + 1)) / (∏ i, ∏ j, Real.Gamma (lam i j * t + 1))

def IsLogCompMono (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t) ∧ ∀ t ∈ Set.Ioi (0 : ℝ), ∀ k : ℕ, 1 ≤ k → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k (fun x => Real.log (f x)) t

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (α : Fin m → ℝ) (β : Fin n → ℝ) (lam : Fin m → Fin n → ℝ),
      (∀ i, 0 < α i ∧ α i ≤ 1) →
      (∀ j, 0 < β j ∧ β j ≤ 1) →
      (∀ i j, 0 < lam i j ∧ lam i j ≤ 1) →
      (∀ i, ∑ j, lam i j = α i) →
      (∀ j, ∑ i, lam i j = β j) →
      (∑ i, α i) = (∑ j, β j) →
      (∑ j, β j) = (∑ i, ∑ j, lam i j) →
      (∑ i, ∑ j, lam i j) = (∑ j, ∑ i, lam i j) →
      (∑ j, ∑ i, lam i j) ≤ 1 →
      IsLogCompMono (gFun m n α β lam)

end Audit.A3308s7
