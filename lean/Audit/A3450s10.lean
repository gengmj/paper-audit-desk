import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s10

noncomputable def posPart {X : Type} (f : X → ℝ) : X → ℝ :=
  fun x => max (f x) 0

noncomputable def maxFam {X : Type} {r : ℕ} (ψ : Fin r → X → ℝ) : X → ℝ :=
  fun x => ⨆ i, ψ i x

noncomputable def infNorm {X : Type} (f : X → ℝ) : ℝ :=
  ⨆ x, |f x|

def prodSet {X : Type} (Ψ : Set (X → ℝ)) (d : ℕ) : Set (X → ℝ) :=
  {ω | ∃ j, j ≤ d ∧ ∃ φ : Fin j → X → ℝ, (∀ i, φ i ∈ Ψ) ∧
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ω = fun x => s * ∏ i, φ i x}

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ d : ℕ, ∃ M : ℝ,
      ∀ (X : Type) [Fintype X] (Ψ : Set (X → ℝ)),
        (∀ φ ∈ Ψ, ∀ x, -2 ≤ φ x ∧ φ x ≤ 2) →
        ∀ (r : ℕ) (ψ : Fin r → X → ℝ),
          (∀ i, ψ i ∈ convexHull ℝ Ψ) →
          ∃ ω : X → ℝ,
            (∃ z : X → ℝ, z ∈ convexHull ℝ (prodSet Ψ d) ∧ ω = M • z) ∧
            infNorm (posPart (maxFam ψ) - ω) < ε

end Audit.A3450s10
