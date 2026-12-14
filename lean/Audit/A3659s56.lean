import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3659s56

def l1Norm {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∑ i, |x i|

noncomputable def l2Norm {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  Real.sqrt (∑ i, (x i) ^ 2)

def matVec {n m : ℕ} (A : Fin n → Fin m → ℝ) (x : Fin m → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, A i j * x j

def vecSub {k : ℕ} (x y : Fin k → ℝ) : Fin k → ℝ :=
  fun i => x i - y i

def vecAdd {k : ℕ} (x y : Fin k → ℝ) : Fin k → ℝ :=
  fun i => x i + y i

def ricProp {n m : ℕ} (A : Fin n → Fin m → ℝ) (k : ℕ) (d : ℝ) : Prop :=
  ∀ (T : Finset (Fin m)) (c : Fin m → ℝ),
    T.card ≤ k →
    (∀ i, i ∉ T → c i = 0) →
    (1 - d) * (l2Norm c) ^ 2 ≤ (l2Norm (matVec A c)) ^ 2 ∧
    (l2Norm (matVec A c)) ^ 2 ≤ (1 + d) * (l2Norm c) ^ 2

def isLeastRic {n m : ℕ} (A : Fin n → Fin m → ℝ) (k : ℕ) (d : ℝ) : Prop :=
  ricProp A k d ∧ ∀ d', ricProp A k d' → d ≤ d'

def approxTo (a b : ℝ) : Prop :=
  |a - b| < 1 / 100

noncomputable def claim_1 : Prop :=
  ∃ (F G : ℝ → ℝ),
    approxTo (F (1 / 5)) (1204 / 100) ∧
    approxTo (F (1 / 5)) (877 / 100) ∧
    ∀ (n m S : ℕ) (A : Fin n → Fin m → ℝ) (δ : ℕ → ℝ),
      (∀ k, isLeastRic A k (δ k)) →
      δ (3 * S) + 3 * δ (4 * S) < 2 →
      ∀ (ε : ℝ) (x0 : Fin m → ℝ) (e : Fin n → ℝ),
        l2Norm e ≤ ε →
        ∀ (y : Fin n → ℝ),
          y = vecAdd (matVec A x0) e →
          ∀ (xSharp : Fin m → ℝ),
            l2Norm (vecSub (matVec A xSharp) y) ≤ ε →
            (∀ x : Fin m → ℝ,
              l2Norm (vecSub (matVec A x) y) ≤ ε →
              l1Norm xSharp ≤ l1Norm x) →
            ∀ (T0 : Finset (Fin m)) (x0S : Fin m → ℝ),
              T0.card = S →
              (∀ i, x0S i = if i ∈ T0 then x0 i else 0) →
              (∀ i, i ∈ T0 → ∀ j, j ∉ T0 → |x0 j| ≤ |x0 i|) →
              l2Norm (vecSub xSharp x0) ≤
                F (δ (4 * S)) * ε +
                G (δ (4 * S)) *
                  (l1Norm (vecSub x0 x0S) / Real.sqrt S)

end Audit.A3659s56
