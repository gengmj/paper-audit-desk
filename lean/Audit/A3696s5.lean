import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s5

noncomputable def l2norm {ι : Type*} [Fintype ι] (c : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, c i ^ 2)

def supportedOn {ι : Type*} (c : ι → ℝ) (T : Finset ι) : Prop :=
  ∀ j, j ∉ T → c j = 0

def deltaPred {p : ℕ} {ι : Type*} [Fintype ι] (v : ι → EuclideanSpace ℝ (Fin p)) (S : ℕ) (δ : ℝ) : Prop :=
  ∀ (T : Finset ι), T.card ≤ S → ∀ (c : ι → ℝ), supportedOn c T →
    (1 - δ) * (l2norm c) ^ 2 ≤ ‖∑ j ∈ T, c j • v j‖ ^ 2 ∧
    ‖∑ j ∈ T, c j • v j‖ ^ 2 ≤ (1 + δ) * (l2norm c) ^ 2

def thetaPred {p : ℕ} {ι : Type*} [Fintype ι] (v : ι → EuclideanSpace ℝ (Fin p)) (S S' : ℕ) (θ : ℝ) : Prop :=
  ∀ (T T' : Finset ι), T.card ≤ S → T'.card ≤ S' → (∀ j, j ∈ T → j ∉ T') →
    ∀ (c c' : ι → ℝ), supportedOn c T → supportedOn c' T' →
    |@inner ℝ (EuclideanSpace ℝ (Fin p)) _ (∑ j ∈ T, c j • v j) (∑ j ∈ T', c' j • v j)| ≤
      θ * l2norm c * l2norm c'

def claim_1 : Prop :=
  ∀ (p : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] (v : ι → EuclideanSpace ℝ (Fin p))
    (S S' : ℕ) (δS θSS' θS : ℝ),
    1 ≤ S → 1 ≤ S' → δS < 1 →
    deltaPred v S δS →
    (∀ δ', deltaPred v S δ' → δS ≤ δ') →
    thetaPred v S S' θSS' →
    (∀ θ', thetaPred v S S' θ' → θSS' ≤ θ') →
    thetaPred v S S θS →
    (∀ θ', thetaPred v S S θ' → θS ≤ θ') →
    ∃ K : ℝ, 0 < K ∧
      ∀ (c : ι → ℝ) (T : Finset ι), T.card ≤ S → supportedOn c T →
        ∃ w : EuclideanSpace ℝ (Fin p),
          w ∈ Submodule.span ℝ (Set.range v) ∧
          (∀ j ∈ T, @inner ℝ (EuclideanSpace ℝ (Fin p)) _ w (v j) = c j) ∧
          ‖w‖ ≤ K * l2norm c ∧
          ∃ E : Finset ι,
            (∀ j, j ∈ E → j ∉ T) ∧
            E.card ≤ S' ∧
            (∀ j, j ∉ T ∪ E →
              |@inner ℝ (EuclideanSpace ℝ (Fin p)) _ w (v j)| ≤
                θSS' / ((1 - δS) * Real.sqrt (S' : ℝ)) * l2norm c) ∧
            Real.sqrt (∑ j ∈ E, |@inner ℝ (EuclideanSpace ℝ (Fin p)) _ w (v j)| ^ 2) ≤
              θS / (1 - δS) * l2norm c

end Audit.A3696s5
