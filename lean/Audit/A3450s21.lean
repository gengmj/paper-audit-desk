import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s21

open scoped BigOperators
open MeasureTheory
def isMultilinear {X : Type*} {m : ℕ} (κ : (Fin m -> (X -> ℝ)) -> ℝ) : Prop :=
  ∀ (i : Fin m) (v u t : Fin m -> (X -> ℝ)) (a b : ℝ) (x : X),
    κ (Function.update v i (fun y => a * u i y + b * t i y)) =
      a * κ (Function.update v i (u i)) + b * κ (Function.update v i (t i))
def claim_1 : Prop :=
  ∀ (X Ω : Type*) [MeasurableSpace Ω] (mΩ : Measure Ω) [IsProbabilityMeasure mΩ] (m : ℕ),
    ∀ (f : Fin m -> (X -> ℝ)) (g : Fin m -> Ω -> (X -> ℝ)) (κ : (Fin m -> (X -> ℝ)) -> ℝ),
      (∀ i x, f i x = ∫ ω, g i ω x ∂mΩ) ->
      isMultilinear κ ->
      κ f = ∫ ω, κ (fun i => g i ω) ∂mΩ

end Audit.A3450s21
