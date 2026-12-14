import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3311s3

noncomputable def stepChi (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ p ∈ S, x ^ p.1 * y ^ p.2

def walkCount (S : Finset (ℤ × ℤ)) : ℕ → ℤ × ℤ → ℕ
  | 0, p => if p = (0, 0) then 1 else 0
  | n + 1, p =>
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then ∑ s ∈ S, walkCount S n (p - s) else 0

def excCount (S : Finset (ℤ × ℤ)) (n : ℕ) : ℕ :=
  walkCount S n (0, 0)

def notContainedHalfPlane (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ a b : ℝ, ¬ (a = 0 ∧ b = 0) →
    ∃ p ∈ S, a * (p.1 : ℝ) + b * (p.2 : ℝ) < 0

def hasGcdPeriod (S : Finset (ℤ × ℤ)) (d : ℕ) : Prop :=
  ∀ i j : ℕ,
    (∃ n : ℕ, walkCount S n ((i : ℤ), (j : ℤ)) ≠ 0) ∧
    (∀ n : ℕ, walkCount S n ((i : ℤ), (j : ℤ)) ≠ 0 → d ∣ n) ∧
    (∀ d' : ℕ, (∀ n : ℕ, walkCount S n ((i : ℤ), (j : ℤ)) ≠ 0 → d' ∣ n) → d' ∣ d)

def aperiodicWalk (S : Finset (ℤ × ℤ)) : Prop :=
  hasGcdPeriod S 1

def periodicWalk (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ d : ℕ, d ≠ 1 ∧ hasGcdPeriod S d

noncomputable def derivX (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => stepChi S t y) x

noncomputable def derivY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => stepChi S x t) y

noncomputable def secondXX (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => derivX S t y) x

noncomputable def secondYY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => derivY S x t) y

noncomputable def secondXY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => derivY S t y) x

noncomputable def rhoOf (S : Finset (ℤ × ℤ)) (x₀ y₀ : ℝ) : ℝ :=
  stepChi S x₀ y₀

noncomputable def cOf (S : Finset (ℤ × ℤ)) (x₀ y₀ : ℝ) : ℝ :=
  secondXY S x₀ y₀ / Real.sqrt (secondXX S x₀ y₀ * secondYY S x₀ y₀)

noncomputable def alphaOf (S : Finset (ℤ × ℤ)) (x₀ y₀ : ℝ) : ℝ :=
  -1 - Real.pi / Real.arccos (- cOf S x₀ y₀)

noncomputable def asymptoticAperiodic (S : Finset (ℤ × ℤ)) (K rho alpha : ℝ) : Prop :=
  Filter.Tendsto
    (fun n : ℕ => (excCount S n : ℝ) / (K * rho ^ n * (n : ℝ) ^ alpha))
    Filter.atTop (nhds 1)

noncomputable def asymptoticPeriodic (S : Finset (ℤ × ℤ)) (K rho alpha : ℝ) : Prop :=
  Filter.Tendsto
    (fun n : ℕ => (excCount S (2 * n) : ℝ) / (K * rho ^ (2 * n) * ((2 * n : ℕ) : ℝ) ^ alpha))
    Filter.atTop (nhds 1)

noncomputable def claim_1 : Prop :=
  ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S,
      (p.1 = -1 ∨ p.1 = 0 ∨ p.1 = 1) ∧
      (p.2 = -1 ∨ p.2 = 0 ∨ p.2 = 1)) →
    notContainedHalfPlane S →
    ∃ x₀ y₀ : ℝ,
      0 < x₀ ∧ 0 < y₀ ∧
      derivX S x₀ y₀ = 0 ∧ derivY S x₀ y₀ = 0 ∧
      (∀ x y : ℝ, 0 < x → 0 < y → derivX S x y = 0 → derivY S x y = 0 → x = x₀ ∧ y = y₀) ∧
      ∃ K : ℝ, 0 < K ∧
        (aperiodicWalk S → asymptoticAperiodic S K (rhoOf S x₀ y₀) (alphaOf S x₀ y₀)) ∧
        (periodicWalk S →
          (∀ d : ℕ, hasGcdPeriod S d → d = 2) ∧
          asymptoticPeriodic S K (rhoOf S x₀ y₀) (alphaOf S x₀ y₀) ∧
          ∀ n : ℕ, excCount S (2 * n + 1) = 0)

end Audit.A3311s3
