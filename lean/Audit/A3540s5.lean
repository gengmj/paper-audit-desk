import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s5

noncomputable def dotC {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  Finset.sum Finset.univ (fun i => a i * b i)

noncomputable def WstarSet {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w | w ∈ S ∧ ∀ v ∈ S, dotC c w ≤ dotC c v}

noncomputable def zstarFun {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  sInf (Set.image (fun w => dotC c w) S)

noncomputable def ellTFun {d : ℕ} (S : Set (Fin d → ℝ)) (chat c : Fin d → ℝ) : ℝ :=
  sSup (Set.image (fun w => dotC c w) (WstarSet S chat)) - zstarFun S c

noncomputable def ellSFun {d : ℕ} (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ)) (chat c : Fin d → ℝ) : ℝ :=
  sSup (Set.image (fun w => dotC (c - 2 • chat) w) S) + 2 * dotC chat (wstar c) - zstarFun S c

noncomputable def condMeanFun {d p : ℕ} (condDist : (Fin p → ℝ) → MeasureTheory.Measure (Fin d → ℝ)) (x : Fin p → ℝ) : Fin d → ℝ :=
  MeasureTheory.integral (condDist x) (fun c => c)

noncomputable def riskTFun {d p : ℕ} (S : Set (Fin d → ℝ)) (mu : MeasureTheory.Measure ((Fin p → ℝ) × (Fin d → ℝ))) (f : (Fin p → ℝ) → (Fin d → ℝ)) : ℝ :=
  MeasureTheory.integral mu (fun z => ellTFun S (f z.1) z.2)

noncomputable def riskSFun {d p : ℕ} (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ)) (mu : MeasureTheory.Measure ((Fin p → ℝ) × (Fin d → ℝ))) (f : (Fin p → ℝ) → (Fin d → ℝ)) : ℝ :=
  MeasureTheory.integral mu (fun z => ellSFun S wstar (f z.1) z.2)

def isMinimizer {d p : ℕ} (R : ((Fin p → ℝ) → (Fin d → ℝ)) → ℝ) (f : (Fin p → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ g : (Fin p → ℝ) → (Fin d → ℝ), Measurable g → R f ≤ R g

def claim_1 : Prop :=
  ∀ {d p : ℕ}, 0 < d → 0 < p →
  ∀ (S : Set (Fin d → ℝ)),
  ∀ (wstar : (Fin d → ℝ) → (Fin d → ℝ)),
  ∀ (mu : MeasureTheory.Measure ((Fin p → ℝ) × (Fin d → ℝ))),
  ∀ (condDist : (Fin p → ℝ) → MeasureTheory.Measure (Fin d → ℝ)),
  S.Nonempty →
  IsCompact S →
  Convex ℝ S →
  (∀ c, wstar c ∈ WstarSet S c) →
  MeasureTheory.IsProbabilityMeasure mu →
  (∀ x, MeasureTheory.IsProbabilityMeasure (condDist x)) →
  (∀ φ : ((Fin p → ℝ) × (Fin d → ℝ)) → ℝ,
    Measurable φ →
    MeasureTheory.integral mu φ =
      MeasureTheory.integral (MeasureTheory.Measure.map Prod.fst mu) (fun x => MeasureTheory.integral (condDist x) (fun c => φ (x, c)))) →
  Filter.Eventually (fun x => ∃! w, w ∈ WstarSet S (condMeanFun condDist x)) (MeasureTheory.ae (MeasureTheory.Measure.map Prod.fst mu)) →
  (∀ x, MeasureTheory.Measure.map (fun c => 2 • condMeanFun condDist x - c) (condDist x) = condDist x) →
  (∀ x, MeasureTheory.Measure.AbsolutelyContinuous (condDist x) MeasureTheory.volume) →
  (interior S).Nonempty →
  ∀ f : (Fin p → ℝ) → (Fin d → ℝ), Measurable f →
  isMinimizer (riskSFun S wstar mu) f →
  (Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.Measure.map Prod.fst mu)) f (condMeanFun condDist) ∧ isMinimizer (riskTFun S mu) f)

end Audit.A3540s5
