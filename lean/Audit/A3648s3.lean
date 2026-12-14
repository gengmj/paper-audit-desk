import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3648s3

def linComb {J : Type} [DecidableEq J] {p : ℕ} (v : J → Fin p → ℝ) (T : Finset J) (c : J → ℝ) : Fin p → ℝ := fun i => ∑ j ∈ T, c j * v j i
def normSq {p : ℕ} (x : Fin p → ℝ) : ℝ := ∑ i, x i ^ 2
def coeffSq {J : Type} [DecidableEq J] (T : Finset J) (c : J → ℝ) : ℝ := ∑ j ∈ T, c j ^ 2
def innProd {p : ℕ} (x y : Fin p → ℝ) : ℝ := ∑ i, x i * y i
def l1norm {J : Type} [Fintype J] (c : J → ℝ) : ℝ := ∑ j, |c j|
noncomputable def deltaC {J : Type} [DecidableEq J] {p : ℕ} (v : J → Fin p → ℝ) (S : ℕ) : ℝ := sInf {d : ℝ | ∀ T : Finset J, ∀ c : J → ℝ, T.card ≤ S → (1 - d) * coeffSq T c ≤ normSq (linComb v T c) ∧ normSq (linComb v T c) ≤ (1 + d) * coeffSq T c}
noncomputable def thetaC {J : Type} [DecidableEq J] {p : ℕ} (v : J → Fin p → ℝ) (S S' : ℕ) : ℝ := sInf {t : ℝ | ∀ T T' : Finset J, ∀ c c' : J → ℝ, Disjoint T T' → T.card ≤ S → T'.card ≤ S' → |innProd (linComb v T c) (linComb v T' c')| ≤ t * Real.sqrt (coeffSq T c) * Real.sqrt (coeffSq T' c')}
def claim_1 : Prop := ∀ {J : Type} [Fintype J] [DecidableEq J] {p : ℕ} (v : J → Fin p → ℝ) (S : ℕ), 1 ≤ S → deltaC v S + thetaC v S S + thetaC v S (2 * S) < 1 → ∀ T : Finset J, ∀ c : J → ℝ, (∀ j, j ∉ T → c j = 0) → T.card ≤ S → (∀ d : J → ℝ, linComb v Finset.univ d = linComb v Finset.univ c → l1norm d ≤ l1norm c → d = c) ∧ (∀ d : J → ℝ, linComb v Finset.univ d = linComb v Finset.univ c → d ≠ c → l1norm c < l1norm d)

end Audit.A3648s3
