import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2807s3

def MultiDegree (θ : ℕ) := Fin θ → ℕ

def MultiDegreeLt (θ : ℕ) (a b : MultiDegree θ) : Prop :=
  (∀ i, a i ≤ b i) ∧ a ≠ b

def generatorsBelow {θ : ℕ} {A : Type*}
    (deg : A → MultiDegree θ) (S : Set A) (α : MultiDegree θ) : Set A :=
  {x | x ∈ S ∧ MultiDegreeLt θ (deg x) α}

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] (θ : ℕ) (A : Type*) [Ring A] [Algebra K A]
    (deg : A → MultiDegree θ) (I : Ideal A) (S T : Set A),
    Ideal.span S = I →
    Ideal.span T = I →
    (∀ s ∈ S, ∀ s' ∈ S, deg s = deg s' → s = s') →
    (∀ t ∈ T, ∀ t' ∈ T, deg t = deg t' → t = t') →
    (∀ s ∈ S, Ideal.span (S \ {s}) ≠ I) →
    (∀ t ∈ T, Ideal.span (T \ {t}) ≠ I) →
    ∀ α : MultiDegree θ,
      (∃ s ∈ S, deg s = α) →
      (∀ s ∈ S, deg s = α →
        ∃ t ∈ T, ∃ c : Kˣ, s - (c : K) • t ∈ Ideal.span (generatorsBelow deg S α)) ∧
      Ideal.span (generatorsBelow deg S α) = Ideal.span (generatorsBelow deg T α)

end Audit.A2807s3
