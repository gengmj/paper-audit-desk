import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s23

def SmoothGrad {E : Type*} [NormedAddCommGroup E] (N : ℕ) (grad : Fin N → E → E) (β : ℝ) : Prop :=
  ∀ i x y, ‖grad i x - grad i y‖ ≤ β * ‖x - y‖

def StronglyConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N : ℕ)
    (f : Fin N → E → ℝ) (grad : Fin N → E → E) (μ : ℝ) : Prop :=
  ∀ i x y, inner ℝ (grad i x) (y - x) ≤ - (f i x - f i y + (μ / 2) * ‖x - y‖ ^ 2)

def HessianSimilar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ)
    (hess : Fin N → E → (E →L[ℝ] E)) (hessAvg : E → (E →L[ℝ] E)) (δ : ℝ) : Prop :=
  ∀ i x, ‖hess i x - hessAvg x‖ ≤ δ

def VarianceBound {E : Type*} (N : ℕ) (ev : Fin N → E → ℝ) (σ : ℝ) : Prop :=
  ∀ i x, ev i x ≤ σ ^ 2

def IsQuadraticFamily {d N : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (A : Fin N → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (xstar : Fin N → EuclideanSpace ℝ (Fin d)),
    (∀ u v, inner ℝ u ((∑ i, A i) v) = inner ℝ ((∑ i, A i) u) v) ∧
    ∀ i x, f i x - f i (xstar i) = (1 / 2) * inner ℝ (x - xstar i) (A i (x - xstar i))

def claim_1 : Prop :=
  ∀ (d N K : ℕ) (β δ σ η ηg : ℝ) (S : ℕ),
    ∀ (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
      (grad : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hess : Fin N → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
      (hessAvg : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
      (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (ev : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
      (y : Fin N → ℕ → EuclideanSpace ℝ (Fin d))
      (xprev xr Exr : EuclideanSpace ℝ (Fin d)) (Efxr : ℝ),
    0 < N → 0 < K → ηg = 1 → S = N → η ≤ max (1 / (2 * δ * (K : ℝ))) (1 / β) →
    IsQuadraticFamily f → HessianSimilar N hess hessAvg δ → SmoothGrad N grad β →
    VarianceBound N ev σ →
    (∀ i, y i 0 = xprev) →
    (∀ i k, k < K → y i (k + 1) = y i k - η • (g i (y i k) +
      ((N : ℝ)⁻¹ • ∑ j, grad j xprev) - grad i xprev)) →
    xr = (N : ℝ)⁻¹ • ∑ i, y i K →
    (Efxr ≤ ((N : ℝ)⁻¹ * ∑ i, f i Exr) + 3 * (K : ℝ) * β * (σ ^ 2 / (N : ℝ))) ∧
    (∀ μ : ℝ, 0 < μ → StronglyConvex N f grad μ →
      Efxr ≤ ((N : ℝ)⁻¹ * ∑ i, f i Exr) +
        β * (σ ^ 2 / (N : ℝ)) * ∑ j ∈ Finset.range K, (1 - μ * η) ^ j)

end Audit.A3673s23
