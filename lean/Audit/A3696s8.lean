import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s8

noncomputable def eNorm {m : ℕ} (c : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i, (c i) ^ 2)

noncomputable def eInner {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  ∑ i, x i * y i

noncomputable def l1Norm {m : ℕ} (c : Fin m → ℝ) : ℝ :=
  ∑ i, |c i|

noncomputable def applyMat {K m : ℕ} (F : Matrix (Fin K) (Fin m) ℝ) (c : Fin m → ℝ) : Fin K → ℝ :=
  fun i => ∑ j, F i j * c j

noncomputable def suppFinset {m : ℕ} (c : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => c i ≠ 0)

noncomputable def suppCard {m : ℕ} (c : Fin m → ℝ) : ℕ :=
  (suppFinset c).card

def validDelta {K m : ℕ} (F : Matrix (Fin K) (Fin m) ℝ) (S : ℕ) (δ : ℝ) : Prop :=
  ∀ c : Fin m → ℝ, suppCard c ≤ S →
    (1 - δ) * (eNorm c) ^ 2 ≤ (eNorm (applyMat F c)) ^ 2 ∧
    (eNorm (applyMat F c)) ^ 2 ≤ (1 + δ) * (eNorm c) ^ 2

noncomputable def deltaOf {K m : ℕ} (F : Matrix (Fin K) (Fin m) ℝ) (S : ℕ) : ℝ :=
  sInf {δ : ℝ | validDelta F S δ}

def validTheta {K m : ℕ} (F : Matrix (Fin K) (Fin m) ℝ) (S S' : ℕ) (θ : ℝ) : Prop :=
  ∀ c c' : Fin m → ℝ, suppCard c ≤ S → suppCard c' ≤ S' →
    Disjoint (suppFinset c) (suppFinset c') →
    |eInner (applyMat F c) (applyMat F c')| ≤ θ * eNorm c * eNorm c'

noncomputable def thetaOf {K m : ℕ} (F : Matrix (Fin K) (Fin m) ℝ) (S S' : ℕ) : ℝ :=
  sInf {θ : ℝ | validTheta F S S' θ}

def compressible {m : ℕ} (α : Fin m → ℝ) (B s : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ m →
    ∀ T : Finset (Fin m), T.card = k →
      ∃ i ∈ T, |α i| ≤ B * (k : ℝ) ^ (-s)

def isSharp {K m : ℕ} (F : Matrix (Fin K) (Fin m) ℝ) (α d : Fin m → ℝ) : Prop :=
  applyMat F d = applyMat F α ∧ ∀ z : Fin m → ℝ, applyMat F z = applyMat F α → l1Norm d ≤ l1Norm z

def claim_1 : Prop :=
  ∀ (m K S : ℕ) (B s : ℝ) (F : Matrix (Fin K) (Fin m) ℝ)
    (sol : (Fin m → ℝ) → (Fin m → ℝ)),
    1 ≤ S → S ≤ K → 1 ≤ s →
    (∀ α : Fin m → ℝ, isSharp F α (sol α)) →
    deltaOf F S + 2 * thetaOf F S S + thetaOf F S (2 * S) < 1 →
    ∃ C : ℝ,
      (⨆ (α : Fin m → ℝ), ⨆ (_ : compressible α B s), eNorm (fun i => α i - sol α i)) ≤
        C * ((K : ℝ) / ((K : ℝ) / (S : ℝ))) ^ (-(s - 1 / 2))

end Audit.A3696s8
