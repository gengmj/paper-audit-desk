import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s14

abbrev Space3 (N : ℕ) : Type := Fin N → ZMod 3
def dot3 {N : ℕ} (x y : Space3 N) : ZMod 3 := ∑ i, x i * y i
noncomputable def e3 (t : ZMod 3) : ℂ :=
  if t = 0 then 1
  else if t = 1 then (-1 / 2 + (Real.sqrt 3 / 2) * Complex.I)
  else (-1 / 2 - (Real.sqrt 3 / 2) * Complex.I)
noncomputable def hatA {N : ℕ} (A : Finset (Space3 N)) (x : Space3 N) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, e3 (dot3 a x)
def GeImp (a b : ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ c * b ≤ a
def LeImp (a b : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ a ≤ C * b
def IsCap {N : ℕ} (A : Finset (Space3 N)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b ∨ b = c ∨ a = c
noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (ε ρ : ℝ) (A : Finset (Space3 N)),
    0 < ε →
    (A.card : ℝ) = ρ * (3 : ℝ) ^ N →
    (3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε) < (A.card : ℝ) →
    IsCap A →
    ∃ cΔ : ℝ, 0 < cΔ ∧ ∃ Δ : Finset (Space3 N),
      Δ = Finset.univ.filter
        (fun x => x ≠ 0 ∧ cΔ * ρ ^ 2 ≤ ‖hatA A x‖) ∧
      GeImp (∑ x ∈ Finset.univ.filter (fun x : Space3 N => x ≠ 0),
        ‖hatA A x‖ ^ 3) (ρ ^ 3) ∧
      GeImp (∑ x ∈ Δ, ‖hatA A x‖ ^ 3) (ρ ^ 3) ∧
      GeImp (Δ.card : ℝ) ((N : ℝ) ^ 3) ∧
      LeImp (Δ.card : ℝ) ((N : ℝ) ^ (3 + 3 * ε))

end Audit.A3490s14
