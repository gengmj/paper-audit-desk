import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s4

def linComb {J : Type} [DecidableEq J] {p : ℕ} (v : J → Fin p → ℝ) (T : Finset J) (c : J → ℝ) : Fin p → ℝ := fun i => ∑ j ∈ T, c j * v j i
def normSq {p : ℕ} (x : Fin p → ℝ) : ℝ := ∑ i, x i ^ 2
def coeffSq {J : Type} [DecidableEq J] (T : Finset J) (c : J → ℝ) : ℝ := ∑ j ∈ T, c j ^ 2
def innProd {p : ℕ} (x y : Fin p → ℝ) : ℝ := ∑ i, x i * y i
def l1norm {J : Type} [Fintype J] (c : J → ℝ) : ℝ := ∑ j, |c j|
noncomputable def deltaC {J : Type} [DecidableEq J] {p : ℕ} (v : J → Fin p → ℝ) (S : ℕ) : ℝ := sInf {d : ℝ | ∀ T : Finset J, ∀ c : J → ℝ, T.card ≤ S → (1 - d) * coeffSq T c ≤ normSq (linComb v T c) ∧ normSq (linComb v T c) ≤ (1 + d) * coeffSq T c}
noncomputable def thetaC {J : Type} [DecidableEq J] {p : ℕ} (v : J → Fin p → ℝ) (S S' : ℕ) : ℝ := sInf {t : ℝ | ∀ T T' : Finset J, ∀ c c' : J → ℝ, Disjoint T T' → T.card ≤ S → T'.card ≤ S' → |innProd (linComb v T c) (linComb v T' c')| ≤ t * Real.sqrt (coeffSq T c) * Real.sqrt (coeffSq T' c')}
def matVec {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) : Fin m → ℝ := fun i => ∑ k, A i k * x k
def claim_1 : Prop := ∀ (m n p : ℕ), n < m → ∀ (Fmat : Fin p → Fin m → ℝ) (A : Fin m → Fin n → ℝ), (∀ i k, ∑ j, Fmat i j * A j k = 0) → ∀ (S : ℕ), 1 ≤ S → deltaC (fun j i => Fmat i j) S + thetaC (fun j i => Fmat i j) S S + thetaC (fun j i => Fmat i j) S (2 * S) < 1 → ∀ f : Fin n → ℝ, ∀ e : Fin m → ℝ, (Finset.univ.filter (fun i => e i ≠ 0)).card ≤ S → ∀ y : Fin m → ℝ, (∀ i, y i = matVec A f i + e i) → (∀ g : Fin n → ℝ, l1norm (fun i => y i - matVec A g i) ≤ l1norm e → g = f) ∧ (∀ g : Fin n → ℝ, g ≠ f → l1norm e < l1norm (fun i => y i - matVec A g i))

end Audit.A3696s4
