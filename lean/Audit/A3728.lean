import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728

open scoped BigOperators RealInnerProductSpace InnerProductSpace


variable {theoryI theoryΩ theoryE : Type*} [Fintype theoryI] [Fintype theoryΩ]
variable [NormedAddCommGroup theoryE] [InnerProductSpace ℝ theoryE]

noncomputable def SecondFed_expect {J : Type*} [Fintype J] (p : J → ℝ) (a : J → ℝ) : ℝ :=
  ∑ i, p i * a i

noncomputable def SecondFed_mean {J : Type*} [Fintype J] (p : J → ℝ) (v : J → theoryE) : theoryE :=
  ∑ i, p i • v i

structure SecondFed_Weights {J : Type*} [Fintype J] (p : J → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

theorem SecondFed_expect_mono {J : Type*} [Fintype J] {p : J → ℝ} (h : SecondFed_Weights p)
    {a b : J → ℝ} (hab : ∀ i, a i ≤ b i) : SecondFed_expect p a ≤ SecondFed_expect p b :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hab i) (h.nonneg i)

theorem SecondFed_expect_const {J : Type*} [Fintype J] {p : J → ℝ} (h : SecondFed_Weights p) (c : ℝ) :
    SecondFed_expect p (fun _ => c) = c := by
  simp [SecondFed_expect, ← Finset.sum_mul, h.total]

theorem SecondFed_expect_add {J : Type*} [Fintype J] (p : J → ℝ) (a b : J → ℝ) :
    SecondFed_expect p (fun i => a i + b i) = SecondFed_expect p a + SecondFed_expect p b := by
  simp only [SecondFed_expect, mul_add, Finset.sum_add_distrib]

theorem SecondFed_expect_sub {J : Type*} [Fintype J] (p : J → ℝ) (a b : J → ℝ) :
    SecondFed_expect p (fun i => a i - b i) = SecondFed_expect p a - SecondFed_expect p b := by
  simp only [SecondFed_expect, mul_sub, Finset.sum_sub_distrib]

theorem SecondFed_expect_scale {J : Type*} [Fintype J] (p : J → ℝ) (c : ℝ) (a : J → ℝ) :
    SecondFed_expect p (fun i => c * a i) = c * SecondFed_expect p a := by
  rw [SecondFed_expect, SecondFed_expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem SecondFed_inner_mean {J : Type*} [Fintype J] (p : J → ℝ) (x : theoryE) (a : J → theoryE) :
    ⟪x, SecondFed_mean p a⟫_ℝ = SecondFed_expect p (fun i => ⟪x, a i⟫_ℝ) := by
  simp only [SecondFed_mean, SecondFed_expect, inner_sum, real_inner_smul_right]

theorem SecondFed_mean_sub {J : Type*} [Fintype J] (p : J → ℝ) (a b : J → theoryE) :
    SecondFed_mean p (fun i => a i - b i) = SecondFed_mean p a - SecondFed_mean p b := by
  simp only [SecondFed_mean, smul_sub, Finset.sum_sub_distrib]

theorem SecondFed_mean_scale {J : Type*} [Fintype J] (p : J → ℝ) (c : ℝ) (a : J → theoryE) :
    SecondFed_mean p (fun i => c • a i) = c • SecondFed_mean p a := by
  rw [SecondFed_mean, SecondFed_mean, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_comm]

theorem SecondFed_weighted_cauchy {J : Type*} [Fintype J] {p : J → ℝ} (h : SecondFed_Weights p)
    (a : J → ℝ) : (SecondFed_expect p a) ^ 2 ≤ SecondFed_expect p (fun i => a i ^ 2) := by
  let z := SecondFed_expect p a
  have hexp : SecondFed_expect p (fun i => (a i - z) ^ 2) =
      SecondFed_expect p (fun i => a i ^ 2) - z ^ 2 := by
    calc
      _ = SecondFed_expect p (fun i => (a i ^ 2 - (2*z) * a i) + z ^ 2) := by
        congr 1
        funext i
        ring
      _ = _ := by
        rw [SecondFed_expect_add, SecondFed_expect_sub, SecondFed_expect_scale, SecondFed_expect_const h]
        dsimp only [z]
        ring
  have hn : 0 ≤ SecondFed_expect p (fun i => (a i - z) ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h.nonneg i) (sq_nonneg _)
  linarith

theorem SecondFed_mean_norm_le {J : Type*} [Fintype J] {p : J → ℝ} (h : SecondFed_Weights p)
    (v : J → theoryE) : ‖SecondFed_mean p v‖ ≤ SecondFed_expect p (fun i => ‖v i‖) := by
  calc
    _ ≤ ∑ i, ‖p i • v i‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.nonneg i)]

theorem SecondFed_weighted_vector_jensen {J : Type*} [Fintype J] {p : J → ℝ}
    (h : SecondFed_Weights p) (v : J → theoryE) : ‖SecondFed_mean p v‖ ^ 2 ≤ SecondFed_expect p (fun i => ‖v i‖ ^ 2) := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (SecondFed_mean_norm_le h v) 2
  exact hsq.trans (SecondFed_weighted_cauchy h _)

noncomputable def SecondFed_uniformWeight {K : ℕ} (_ : Fin K) : ℝ := (K : ℝ)⁻¹

theorem SecondFed_uniform_weights (K : ℕ) (hK : 0 < K) : SecondFed_Weights (SecondFed_uniformWeight (K := K)) := by
  constructor
  · intro i
    exact inv_nonneg.mpr (Nat.cast_nonneg K)
  · have hKnz : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    simp [SecondFed_uniformWeight, nsmul_eq_mul, hKnz]

theorem SecondFed_sample_mean_norm_second_moment {p : theoryI → ℝ} {q : theoryΩ → ℝ} {K : ℕ}
    (hK : 0 < K) (hq : SecondFed_Weights q) (draw : theoryΩ → Fin K → theoryI) (v : theoryI → theoryE)
    (marginal : ∀ j : Fin K, SecondFed_expect q (fun a => ‖v (draw a j)‖ ^ 2) =
      SecondFed_expect p (fun i => ‖v i‖ ^ 2)) :
    SecondFed_expect q (fun a => ‖SecondFed_mean SecondFed_uniformWeight (fun j => v (draw a j))‖ ^ 2)
      ≤ SecondFed_expect p (fun i => ‖v i‖ ^ 2) := by
  let u : Fin K → ℝ := SecondFed_uniformWeight
  calc
    _ ≤ SecondFed_expect q (fun a => SecondFed_expect u (fun j => ‖v (draw a j)‖ ^ 2)) :=
      SecondFed_expect_mono hq fun a => SecondFed_weighted_vector_jensen (SecondFed_uniform_weights K hK) _
    _ = SecondFed_expect u (fun j => SecondFed_expect q (fun a => ‖v (draw a j)‖ ^ 2)) := by
      unfold SecondFed_expect
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by
      simp only [marginal]
      exact SecondFed_expect_const (SecondFed_uniform_weights K hK) _

theorem SecondFed_sample_linear_moment {p : theoryI → ℝ} {q : theoryΩ → ℝ} {K : ℕ}
    (hK : 0 < K) (draw : theoryΩ → Fin K → theoryI) (v : theoryI → theoryE) (g : theoryE)
    (marginal : ∀ j : Fin K, SecondFed_expect q (fun a => ⟪g, v (draw a j)⟫_ℝ) =
      SecondFed_expect p (fun i => ⟪g, v i⟫_ℝ)) :
    SecondFed_expect q (fun a => ⟪g, SecondFed_mean SecondFed_uniformWeight (fun j => v (draw a j))⟫_ℝ) =
      ⟪g, SecondFed_mean p v⟫_ℝ := by
  let u : Fin K → ℝ := SecondFed_uniformWeight
  simp_rw [SecondFed_inner_mean]
  calc
    _ = SecondFed_expect u (fun j => SecondFed_expect q (fun a => ⟪g, v (draw a j)⟫_ℝ)) := by
      unfold SecondFed_expect
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by
      simp only [marginal]
      exact SecondFed_expect_const (SecondFed_uniform_weights K hK) _

theorem SecondFed_distance_from_monotonicity (m γ : ℝ) (d e g : theoryE) (hm : 0 < m)
    (hmono : m * ‖d‖ ^ 2 ≤ ⟪e - g, d⟫_ℝ) (herr : ‖e‖ ≤ γ * ‖g‖) :
    ‖d‖ ≤ ((1 + γ) / m) * ‖g‖ := by
  have herr' : ‖e - g‖ ≤ (1+γ) * ‖g‖ := by
    calc
      _ ≤ ‖e‖ + ‖g‖ := norm_sub_le e g
      _ ≤ γ * ‖g‖ + ‖g‖ := add_le_add_left herr _
      _ = _ := by ring
  have h := hmono.trans ((real_inner_le_norm (e-g) d).trans
    (mul_le_mul_of_nonneg_right herr' (norm_nonneg _)))
  by_cases hz : ‖d‖ = 0
  · rw [hz, div_mul_eq_mul_div]
    exact div_nonneg ((norm_nonneg _).trans herr') hm.le
  · have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hm).2
    apply (mul_le_mul_iff_left₀ hpos).1
    convert h using 1 <;> ring

theorem SecondFed_expected_norm_squared_variance {p : theoryI → ℝ} (h : SecondFed_Weights p) (a : theoryI → theoryE) :
    SecondFed_expect p (fun i => ‖a i - SecondFed_mean p a‖ ^ 2) =
      SecondFed_expect p (fun i => ‖a i‖ ^ 2) - ‖SecondFed_mean p a‖ ^ 2 := by
  calc
    _ = SecondFed_expect p (fun i => ‖a i‖ ^ 2 - 2 * ⟪SecondFed_mean p a, a i⟫_ℝ + ‖SecondFed_mean p a‖ ^ 2) := by
      congr 1
      funext i
      rw [norm_sub_sq_real, real_inner_comm (a i) (SecondFed_mean p a)]
    _ = _ := by
      rw [SecondFed_expect_add, SecondFed_expect_sub, SecondFed_expect_scale, SecondFed_expect_const h, ← SecondFed_inner_mean,
        real_inner_self_eq_norm_sq]
      ring

theorem SecondFed_variance_admissible_ratio {p : theoryI → ℝ} (h : SecondFed_Weights p) (a : theoryI → theoryE)
    (σ ε : ℝ) (he : 0 < ε) (hg : ε ≤ ‖SecondFed_mean p a‖ ^ 2)
    (hv : SecondFed_expect p (fun i => ‖a i - SecondFed_mean p a‖ ^ 2) ≤ σ ^ 2) :
    Real.sqrt (SecondFed_expect p (fun i => ‖a i‖ ^ 2) / ‖SecondFed_mean p a‖ ^ 2) ≤
      Real.sqrt (1 + σ ^ 2 / ε) := by
  rw [SecondFed_expected_norm_squared_variance h a] at hv
  have hq : 0 < ‖SecondFed_mean p a‖ ^ 2 := he.trans_le hg
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ (σ ^ 2 + ‖SecondFed_mean p a‖ ^ 2) / ‖SecondFed_mean p a‖ ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) hq.le
    _ = 1 + σ ^ 2 / ‖SecondFed_mean p a‖ ^ 2 := by rw [add_div, div_self hq.ne', add_comm]
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg σ) he hg) 1

theorem SecondFed_arbitrary_dissimilarity_bound_counterexample :
    ∃ B σ ε : ℝ, 0 < ε ∧
      (∀ w : ℝ, ε < (1:ℝ)^2 → Real.sqrt ((1:ℝ)^2 / (1:ℝ)^2) ≤ B) ∧
      (∀ w : ℝ, (1-(1:ℝ))^2 ≤ σ^2) ∧ B > Real.sqrt (1+σ^2/ε) := by
  refine ⟨2,0,1/2,by norm_num, ?_, ?_, ?_⟩
  · intros
    norm_num
  · intro
    norm_num
  · norm_num

noncomputable def SecondFed_fullCoefficient (L μ m B γ : ℝ) : ℝ :=
  1 / μ - γ * B / μ - L * B * (1 + γ) / (m * μ)
    - L * (1 + γ)^2 * B^2 / (2 * m^2)

noncomputable def SecondFed_samplingPenalty (L m B γ K : ℝ) : ℝ :=
  B * (1 + γ) * Real.sqrt 2 / (m * Real.sqrt K)
    + L * B^2 * (1 + γ)^2 / (m^2*K) * (2 * Real.sqrt (2*K) + 2)

noncomputable def SecondFed_rho (L μ m B γ K : ℝ) : ℝ :=
  SecondFed_fullCoefficient L μ m B γ - SecondFed_samplingPenalty L m B γ K

theorem SecondFed_remark_five_necessary (L μ m B γ K : ℝ) (hL : 0 ≤ L) (hμ : 0 < μ)
    (hm : 0 < m) (hμm : m ≤ μ) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hK : 0 < K)
    (hρ : 0 < SecondFed_rho L μ m B γ K) :
    γ * B < 1 ∧ B / Real.sqrt K < 1 := by
  have hs := Real.sqrt_pos.2 hK
  have hroot : (1:ℝ) ≤ Real.sqrt 2 := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  have hterm : B / (μ * Real.sqrt K) ≤
      B * (1 + γ) * Real.sqrt 2 / (m * Real.sqrt K) := by
    calc
      _ ≤ B / (m * Real.sqrt K) :=
        div_le_div_of_nonneg_left hB (mul_pos hm hs)
          (mul_le_mul_of_nonneg_right hμm hs.le)
      _ ≤ _ := div_le_div_of_nonneg_right
        (by nlinarith [mul_nonneg hB hγ, mul_nonneg hB (sub_nonneg.mpr hroot),
          mul_nonneg (mul_nonneg hB hγ) (sub_nonneg.mpr hroot)])
        (mul_nonneg hm.le hs.le)
  have hfirst : 0 ≤ γ * B / μ := by positivity
  have hsamp : 0 ≤ B * (1 + γ) * Real.sqrt 2 / (m * Real.sqrt K) := by positivity
  have hother1 : 0 ≤ L * B * (1 + γ) / (m * μ) := by positivity
  have hother2 : 0 ≤ L * (1 + γ)^2 * B^2 / (2 * m^2) := by positivity
  have hother3 : 0 ≤ L * B^2 * (1 + γ)^2 / (m^2 * K) * (2 * Real.sqrt (2*K) + 2) := by positivity
  unfold SecondFed_rho SecondFed_fullCoefficient SecondFed_samplingPenalty at hρ
  constructor
  · have ht : γ * B / μ < 1 / μ := by linarith
    exact (div_lt_div_iff_of_pos_right hμ).1 ht
  · have ht : B / (μ*Real.sqrt K) < 1/μ := lt_of_le_of_lt hterm (by linarith)
    rw [mul_comm μ, ← div_div] at ht
    exact (div_lt_div_iff_of_pos_right hμ).1 ht

theorem SecondFed_remark_five_preceding_sufficiency_counterexample :
    ∃ L μ m B γ K : ℝ, 0 < L ∧ 0 < m ∧ m < μ ∧ 1 ≤ B ∧ 0 ≤ γ ∧ γ ≤ 1 ∧
      0 < K ∧ γ*B < 1 ∧ B / Real.sqrt K < 1 ∧ SecondFed_rho L μ m B γ K ≤ 0 := by
  have hroot : (1:ℝ) < Real.sqrt 2 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
  refine ⟨1,2,1,1,0,2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · rw [div_lt_one (by positivity)]
    exact hroot
  · norm_num [SecondFed_rho, SecondFed_fullCoefficient, SecondFed_samplingPenalty, Real.sqrt_ne_zero'.2 (by norm_num : (0:ℝ)<2)]
    linarith [Real.sqrt_nonneg 4]

theorem SecondFed_telescoped_descent (objective gradientMoment : ℕ → ℝ) (lower ρ : ℝ)
    (hbound : ∀ t, lower ≤ objective t)
    (hstep : ∀ t, objective (t+1) ≤ objective t - ρ * gradientMoment t) (T : ℕ) :
    ρ * (∑ t ∈ Finset.range T, gradientMoment t) ≤ objective 0 - lower := by
  have hT : ρ * (∑ t ∈ Finset.range T, gradientMoment t) ≤ objective 0 - objective T := by
    induction T with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hstep t]
  exact hT.trans (sub_le_sub_left (hbound T) _)

theorem SecondFed_averaged_gradient_certificate (objective gradientMoment : ℕ → ℝ) (lower ρ ε : ℝ)
    (hρ : 0 < ρ) (hbound : ∀ t, lower ≤ objective t)
    (hstep : ∀ t, objective (t+1) ≤ objective t - ρ * gradientMoment t)
    (T : ℕ) (hT : 0 < T) (hbudget : objective 0 - lower ≤ (T : ℝ) * (ρ * ε)) :
    (∑ t ∈ Finset.range T, gradientMoment t) / (T : ℝ) ≤ ε := by
  apply (div_le_iff₀ (by exact_mod_cast hT)).2
  apply (mul_le_mul_iff_right₀ hρ).1
  calc
    _ ≤ objective 0 - lower := SecondFed_telescoped_descent objective gradientMoment lower ρ hbound hstep T
    _ ≤ _ := by linarith [show (T : ℝ) * (ρ * ε) = ρ * (ε * (T : ℝ)) by ring]


theorem SecondFed_mean_add {J : Type*} [Fintype J] (p : J → ℝ) (a b : J → theoryE) :
    SecondFed_mean p (fun i => a i + b i) = SecondFed_mean p a + SecondFed_mean p b := by
  simp only [SecondFed_mean, smul_add, Finset.sum_add_distrib]

theorem SecondFed_mean_neg {J : Type*} [Fintype J] (p : J → ℝ) (a : J → theoryE) :
    SecondFed_mean p (fun i => -a i) = -SecondFed_mean p a := by
  simp only [SecondFed_mean, smul_neg, Finset.sum_neg_distrib]

theorem SecondFed_mean_update_identity {p : theoryI → ℝ} (μ : ℝ) (d g₀ g₁ e : theoryI → theoryE)
    (residual : ∀ i, μ • d i = e i - g₁ i) :
    μ • SecondFed_mean p d = -(SecondFed_mean p g₀ + SecondFed_mean p (fun i => g₁ i - g₀ i - e i)) := by
  rw [← SecondFed_mean_scale]
  calc
    _ = SecondFed_mean p (fun i => -(g₀ i + (g₁ i - g₀ i - e i))) := by
      congr 1
      funext i
      rw [residual]
      abel
    _ = _ := by rw [SecondFed_mean_neg, SecondFed_mean_add]

theorem SecondFed_local_dissimilarity_first_moment {p : theoryI → ℝ} (hp : SecondFed_Weights p)
    (g : theoryI → theoryE) (B : ℝ) (hB : 0 ≤ B)
    (hdissim : SecondFed_expect p (fun i => ‖g i‖^2) ≤ B^2*‖SecondFed_mean p g‖^2) :
    SecondFed_expect p (fun i => ‖g i‖) ≤ B*‖SecondFed_mean p g‖ := by
  calc
    _ ≤ Real.sqrt (SecondFed_expect p (fun i => ‖g i‖^2)) :=
      Real.le_sqrt_of_sq_le (SecondFed_weighted_cauchy hp (fun i => ‖g i‖))
    _ ≤ Real.sqrt ((B*‖SecondFed_mean p g‖)^2) := by
      apply Real.sqrt_le_sqrt
      rw [mul_pow]
      exact hdissim
    _ = _ := Real.sqrt_sq (mul_nonneg hB (norm_nonneg _))

theorem SecondFed_local_expected_displacement {p : theoryI → ℝ} (hp : SecondFed_Weights p) (Lscale B : ℝ) (hscale : 0 ≤ Lscale)
    (hB : 0 ≤ B) (g d : theoryI → theoryE) (hd : ∀ i, ‖d i‖ ≤ Lscale*‖g i‖)
    (hdissim : SecondFed_expect p (fun i => ‖g i‖^2) ≤ B^2*‖SecondFed_mean p g‖^2) :
    ‖SecondFed_mean p d‖ ≤ Lscale*B*‖SecondFed_mean p g‖ := by
  calc
    _ ≤ SecondFed_expect p (fun i => ‖d i‖) := SecondFed_mean_norm_le hp _
    _ ≤ SecondFed_expect p (fun i => Lscale*‖g i‖) := SecondFed_expect_mono hp hd
    _ = Lscale*SecondFed_expect p (fun i => ‖g i‖) := SecondFed_expect_scale p _ _
    _ ≤ Lscale*(B*‖SecondFed_mean p g‖) :=
      mul_le_mul_of_nonneg_left (SecondFed_local_dissimilarity_first_moment hp g B hB hdissim) hscale
    _ = _ := by ring

theorem SecondFed_local_expected_displacement_squared {p : theoryI → ℝ} (hp : SecondFed_Weights p) (scale B : ℝ)
    (g d : theoryI → theoryE) (hd : ∀ i, ‖d i‖ ≤ scale*‖g i‖)
    (hdissim : SecondFed_expect p (fun i => ‖g i‖^2) ≤ B^2*‖SecondFed_mean p g‖^2) :
    SecondFed_expect p (fun i => ‖d i‖^2) ≤ scale^2*B^2*‖SecondFed_mean p g‖^2 := by
  calc
    _ ≤ SecondFed_expect p (fun i => (scale*‖g i‖)^2) :=
      SecondFed_expect_mono hp fun i => pow_le_pow_left₀ (norm_nonneg _) (hd i) _
    _ = scale^2*SecondFed_expect p (fun i => ‖g i‖^2) := by simp only [mul_pow, SecondFed_expect_scale]
    _ ≤ scale^2*(B^2*‖SecondFed_mean p g‖^2) :=
      mul_le_mul_of_nonneg_left hdissim (sq_nonneg scale)
    _ = _ := by ring

theorem SecondFed_mean_gradient_mismatch {p : theoryI → ℝ} (hp : SecondFed_Weights p) (L γ scale B : ℝ)
    (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hscale : 0 ≤ scale) (hB : 0 ≤ B) (g₀ g₁ e d : theoryI → theoryE)
    (hsmooth : ∀ i, ‖g₁ i - g₀ i‖ ≤ L*‖d i‖)
    (hd : ∀ i, ‖d i‖ ≤ scale*‖g₀ i‖)
    (herr : ∀ i, ‖e i‖ ≤ γ*‖g₀ i‖)
    (hdissim : SecondFed_expect p (fun i => ‖g₀ i‖^2) ≤ B^2*‖SecondFed_mean p g₀‖^2) :
    ‖SecondFed_mean p (fun i => g₁ i - g₀ i - e i)‖ ≤ (L*scale+γ)*B*‖SecondFed_mean p g₀‖ := by
  calc
    _ ≤ SecondFed_expect p (fun i => ‖g₁ i - g₀ i - e i‖) := SecondFed_mean_norm_le hp _
    _ ≤ SecondFed_expect p (fun i => (L*scale+γ)*‖g₀ i‖) := by
      apply SecondFed_expect_mono hp
      intro i
      calc
        _ ≤ ‖g₁ i - g₀ i‖ + ‖e i‖ := norm_sub_le _ _
        _ ≤ L*‖d i‖ + γ*‖g₀ i‖ := add_le_add (hsmooth i) (herr i)
        _ ≤ L*(scale*‖g₀ i‖) + γ*‖g₀ i‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left (hd i) hL) _
        _ = _ := by ring
    _ = (L*scale+γ)*SecondFed_expect p (fun i => ‖g₀ i‖) := SecondFed_expect_scale p _ _
    _ ≤ (L*scale+γ)*(B*‖SecondFed_mean p g₀‖) :=
      mul_le_mul_of_nonneg_left (SecondFed_local_dissimilarity_first_moment hp g₀ B hB hdissim)
        (by positivity)
    _ = _ := by ring

theorem SecondFed_directional_mean_decrease {p : theoryI → ℝ} (hp : SecondFed_Weights p) (L μ γ scale B : ℝ)
    (hL : 0 ≤ L) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hscale : 0 ≤ scale) (hB : 0 ≤ B)
    (g₀ g₁ e d : theoryI → theoryE) (hsmooth : ∀ i, ‖g₁ i - g₀ i‖ ≤ L*‖d i‖)
    (hd : ∀ i, ‖d i‖ ≤ scale*‖g₀ i‖)
    (herr : ∀ i, ‖e i‖ ≤ γ*‖g₀ i‖)
    (hresidual : ∀ i, μ • d i = e i - g₁ i)
    (hdissim : SecondFed_expect p (fun i => ‖g₀ i‖^2) ≤ B^2*‖SecondFed_mean p g₀‖^2) :
    ⟪SecondFed_mean p g₀, SecondFed_mean p d⟫_ℝ ≤ (-1/μ + (L*scale+γ)*B/μ)*‖SecondFed_mean p g₀‖^2 := by
  let g := SecondFed_mean p g₀
  let M := SecondFed_mean p (fun i => g₁ i - g₀ i - e i)
  have hM : ‖M‖ ≤ (L*scale+γ)*B*‖g‖ :=
    SecondFed_mean_gradient_mismatch hp L γ scale B hL hγ hscale hB g₀ g₁ e d hsmooth hd herr hdissim
  have hI : μ * ⟪g, SecondFed_mean p d⟫_ℝ = -‖g‖^2 - ⟪g, M⟫_ℝ := by
    have hh := congrArg (fun x => ⟪g,x⟫_ℝ) (SecondFed_mean_update_identity (p:=p) μ d g₀ g₁ e hresidual)
    calc
      _ = ⟪g, μ • SecondFed_mean p d⟫_ℝ := (real_inner_smul_right _ _ _).symm
      _ = ⟪g, -(g+M)⟫_ℝ := hh
      _ = _ := by rw [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq]; ring
  have hneg : -⟪g, M⟫_ℝ ≤ (L*scale+γ)*B*‖g‖^2 := by
    calc
      _ ≤ |⟪g, M⟫_ℝ| := neg_le_abs _
      _ ≤ ‖g‖ * ‖M‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖g‖ * ((L*scale+γ)*B*‖g‖) := mul_le_mul_of_nonneg_left hM (norm_nonneg _)
      _ = _ := by ring
  have hdiv : ⟪g, SecondFed_mean p d⟫_ℝ ≤
      (-‖g‖^2 + (L*scale+γ)*B*‖g‖^2)/μ := by
    apply (le_div_iff₀ hμ).2
    rw [mul_comm, hI]
    linarith
  refine hdiv.trans_eq ?_
  field_simp [hμ.ne']
  <;> ring

theorem SecondFed_smooth_expected_descent_from_round_moments
    {p : theoryI → ℝ} {q : theoryΩ → ℝ} (hp : SecondFed_Weights p) (hq : SecondFed_Weights q)
    (f : theoryE → ℝ) (w : theoryE) (L μ m γ B : ℝ)
    (hL : 0 ≤ L) (hμ : 0 < μ) (hm : 0 < m) (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    (g₀ g₁ residual d : theoryI → theoryE) (sample : theoryΩ → theoryE)
    (hgSmooth : ∀ i, ‖g₁ i - g₀ i‖ ≤ L*‖d i‖)
    (hd : ∀ i, ‖d i‖ ≤ ((1+γ)/m)*‖g₀ i‖)
    (herr : ∀ i, ‖residual i‖ ≤ γ*‖g₀ i‖)
    (hresidual : ∀ i, μ • d i = residual i - g₁ i)
    (hdissim : SecondFed_expect p (fun i => ‖g₀ i‖^2) ≤ B^2*‖SecondFed_mean p g₀‖^2)
    (hmean : SecondFed_expect q (fun a => ⟪SecondFed_mean p g₀, sample a⟫_ℝ) = ⟪SecondFed_mean p g₀, SecondFed_mean p d⟫_ℝ)
    (hsecond : SecondFed_expect q (fun a => ‖sample a‖^2) ≤ SecondFed_expect p (fun i => ‖d i‖^2))
    (hupper : ∀ a, f (w + sample a) ≤
      f w + ⟪SecondFed_mean p g₀, sample a⟫_ℝ + (L/2)*‖sample a‖^2) :
    SecondFed_expect q (fun a => f (w + sample a)) ≤ f w - SecondFed_fullCoefficient L μ m B γ * ‖SecondFed_mean p g₀‖^2 := by
  let z := ‖SecondFed_mean p g₀‖
  let scale := (1+γ)/m
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hlinear : ⟪SecondFed_mean p g₀, SecondFed_mean p d⟫_ℝ ≤
      (-1/μ + (L*scale+γ)*B/μ)*z^2 :=
    SecondFed_directional_mean_decrease hp L μ γ scale B hL hμ hγ hscale hB g₀ g₁ residual d
      hgSmooth hd herr hresidual hdissim
  have hsq : SecondFed_expect q (fun a => ‖sample a‖^2) ≤ scale^2*B^2*z^2 :=
    hsecond.trans (SecondFed_local_expected_displacement_squared hp scale B g₀ d hd hdissim)
  calc
    _ ≤ SecondFed_expect q (fun a => f w + ⟪SecondFed_mean p g₀, sample a⟫_ℝ + (L/2)*‖sample a‖^2) :=
      SecondFed_expect_mono hq hupper
    _ = f w + ⟪SecondFed_mean p g₀, SecondFed_mean p d⟫_ℝ + (L/2)*SecondFed_expect q (fun a => ‖sample a‖^2) := by
      rw [SecondFed_expect_add, SecondFed_expect_add, SecondFed_expect_const hq, hmean, SecondFed_expect_scale]
    _ ≤ f w + (-1/μ + (L*scale+γ)*B/μ)*z^2 + (L/2)*(scale^2*B^2*z^2) :=
      add_le_add (add_le_add_right hlinear (f w))
        (mul_le_mul_of_nonneg_left hsq (div_nonneg hL (by norm_num)))
    _ = _ := by
      unfold SecondFed_fullCoefficient
      dsimp [z,scale]
      field_simp [hμ.ne', hm.ne']
      <;> ring

theorem SecondFed_printed_sampling_coefficient_bound (L μ m B γ K gradNorm lhs incumbent : ℝ)
    (hL : 0 ≤ L) (hm : 0 < m) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hK : 0 < K)
    (h : lhs ≤ incumbent - SecondFed_fullCoefficient L μ m B γ * gradNorm^2) :
    lhs ≤ incumbent - SecondFed_rho L μ m B γ K * gradNorm^2 := by
  have hn : 0 ≤ SecondFed_samplingPenalty L m B γ K := by unfold SecondFed_samplingPenalty; positivity
  exact h.trans (by unfold SecondFed_rho; nlinarith [mul_nonneg hn (sq_nonneg gradNorm)])


noncomputable def SecondFed_clusterDraw (a : Fin 4) (j : Fin 2) : Fin 4 :=
  if a = 0 then (if j = 0 then 0 else 1)
  else if a = 1 then (if j = 0 then 1 else 0)
  else if a = 2 then (if j = 0 then 2 else 3)
  else if j = 0 then 3 else 2

noncomputable def SecondFed_clusterPoint (i : Fin 4) : ℝ := if i = 0 ∨ i = 1 then 1 else -1

theorem SecondFed_ordered_cluster_sampling :
    (∀ a, Function.Injective (SecondFed_clusterDraw a)) ∧
    (∀ j : Fin 2, ∀ u : Fin 4 → ℝ, SecondFed_expect SecondFed_uniformWeight (fun a => u (SecondFed_clusterDraw a j)) =
      SecondFed_expect SecondFed_uniformWeight u) := by
  constructor
  · intro a i j hj
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [SecondFed_clusterDraw] at *
  · intro j u
    fin_cases j <;>
      norm_num [SecondFed_expect, SecondFed_uniformWeight, SecondFed_clusterDraw, Fin.sum_univ_succ] <;> ring

theorem SecondFed_sampling_variance_counterexample :
    let p : Fin 4 → ℝ := SecondFed_uniformWeight
    let q : Fin 4 → ℝ := SecondFed_uniformWeight
    let x := SecondFed_clusterPoint
    let xbar : ℝ := SecondFed_mean p x
    let X := fun a => SecondFed_mean SecondFed_uniformWeight (fun j : Fin 2 => x (SecondFed_clusterDraw a j))
    (SecondFed_expect q (fun a => ‖X a - xbar‖^2) = 1) ∧
      (1/(2:ℝ))*SecondFed_expect p (fun i => ‖x i - xbar‖^2) = 1/2 := by
  norm_num [SecondFed_expect, SecondFed_mean, SecondFed_uniformWeight, SecondFed_clusterDraw, SecondFed_clusterPoint, Real.norm_eq_abs,
    Fin.sum_univ_succ, smul_eq_mul]

theorem SecondFed_literal_first_gradient_mismatch_bound_counterexample :
    let grad := fun x : ℝ => x-2
    let wCurrent : ℝ := 0
    let wPreviousLocal : ℝ := 1
    let wNextLocal : ℝ := 1
    let e : ℝ := 0
    (∀ x y, ‖grad x - grad y‖ ≤ ‖x-y‖) ∧
      grad wNextLocal + (wNextLocal-wCurrent) - e = 0 ∧
      ‖e‖ ≤ 0 * ‖grad wCurrent‖ ∧
      ‖grad wNextLocal - grad wCurrent - e‖ > ‖wNextLocal - wPreviousLocal‖ + ‖e‖ := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    have eq : x-2-(y-2)=x-y := by ring
    rw [eq]
  all_goals norm_num [Real.norm_eq_abs]

noncomputable def SecondFed_witnessObjective (x : ℝ) : ℝ := x - x^2/2000

noncomputable def SecondFed_witnessNext (γ : ℝ) : ℝ := (γ-1)/(999/1000)

theorem SecondFed_witness_not_convex :
    (SecondFed_witnessObjective (-1) + SecondFed_witnessObjective 1)/2 < SecondFed_witnessObjective 0 := by
  norm_num [SecondFed_witnessObjective]

theorem SecondFed_witness_local_residual (γ : ℝ) (hγ : 0 ≤ γ) :
    let x := SecondFed_witnessNext γ
    (1-x/1000) + x = γ ∧ |(1-x/1000) + x| = γ*|1| := by
  dsimp [SecondFed_witnessNext]
  constructor
  · ring
  · have he : 1 - (γ - 1) / (999 / 1000) / 1000 + (γ - 1) / (999 / 1000) = γ := by ring
    rw [he, abs_of_nonneg hγ, abs_one, mul_one]

theorem SecondFed_witness_positive_rhos :
    9/10 < SecondFed_rho (1/1000) 1 (999/1000) 1 0 10000 ∧
      0 < SecondFed_rho (1/1000) 1 (999/1000) 1 (1/2) 10000 := by
  have hK : Real.sqrt (10000:ℝ) = 100 := by
    convert Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 100) using 1 <;> norm_num
  have hs₂ : Real.sqrt 2 ≤ (2:ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hs₂K : Real.sqrt 20000 ≤ (200:ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  constructor <;> norm_num [SecondFed_rho, SecondFed_fullCoefficient, SecondFed_samplingPenalty, hK] <;>
    linarith [hs₂, hs₂K]

theorem SecondFed_realized_maximum_is_inadequate_counterexample :
    let q : Fin 2 → ℝ := SecondFed_uniformWeight
    let gamma : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1/2
    (∀ i, 0 < SecondFed_rho (1/1000) 1 (999/1000) 1 (gamma i) 10000) ∧
      SecondFed_expect q (fun i => SecondFed_witnessObjective (SecondFed_witnessNext (gamma i))) >
        SecondFed_witnessObjective 0 - SecondFed_rho (1/1000) 1 (999/1000) 1 (gamma 0) 10000 * ‖(1:ℝ)‖^2 := by
  dsimp
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using (show 0 < SecondFed_rho (1/1000) 1 (999/1000) 1 0 10000 from
        lt_trans (by norm_num) SecondFed_witness_positive_rhos.1)
    · simpa using SecondFed_witness_positive_rhos.2
  · have ha : (-4/5:ℝ) <
        (SecondFed_witnessObjective (SecondFed_witnessNext 0) + SecondFed_witnessObjective (SecondFed_witnessNext (1/2)))/2 := by
      norm_num [SecondFed_witnessObjective, SecondFed_witnessNext]
    have hb := SecondFed_witness_positive_rhos.1
    norm_num only [abs_one, one_pow, mul_one]
    simp only [SecondFed_expect, SecondFed_uniformWeight, Fin.sum_univ_succ, Fin.isValue, Fin.castSucc_zero]
    norm_num
    norm_num [SecondFed_witnessObjective] at *
    linarith [ha, hb]


theorem SecondFed_probability_penalty_display (L m B γ K G Q d first second : ℝ)
    (hL : 0 ≤ L) (hm : 0 < m) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hK : 0 < K)
    (hG : 0 ≤ G) (hd : d ≤ B*(1+γ)/m*G) (hfirst : 0 ≤ first)
    (h1 : first ≤ Real.sqrt second)
    (h2 : second ≤ 2*(B*(1+γ)/m*G)^2 / K)
    (hq : Q ≤ (G+2*L*d)*first + L*second) :
    Q ≤ SecondFed_samplingPenalty L m B γ K * G^2 := by
  let R := B*(1+γ)/m*G
  let s := Real.sqrt K
  have hs : 0 < s := Real.sqrt_pos.2 hK
  have hs2 : s^2 = K := Real.sq_sqrt hK.le
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hfirst' : first ≤ Real.sqrt 2 * R / s := by
    apply h1.trans
    apply (Real.sqrt_le_left (by positivity : 0 ≤ Real.sqrt 2 * R / s)).2
    calc
      _ ≤ 2*R^2/K := h2
      _ = (Real.sqrt 2*R/s)^2 := by
        rw [← hs2, div_pow, mul_pow (Real.sqrt 2) R, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have he : G + 2*L*d ≤ G + 2*L*R :=
    add_le_add_right (mul_le_mul_of_nonneg_left hd (by positivity)) G
  calc
    _ ≤ (G+2*L*d)*first+L*second := hq
    _ ≤ (G+2*L*R)*(Real.sqrt 2*R/s) + L*(2*R^2/K) := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left h2 hL)
      exact (mul_le_mul_of_nonneg_right he hfirst).trans
        (mul_le_mul_of_nonneg_left hfirst' (by positivity))
    _ = _ := by
      unfold SecondFed_samplingPenalty
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      change _ = (B*(1+γ)*Real.sqrt 2/(m*s) +
        L*B^2*(1+γ)^2/(m^2*K)*(2*(Real.sqrt 2*s)+2))*G^2
      rw [← hs2]
      dsimp only [R]
      field_simp [hm.ne', hs.ne']
      <;> ring

theorem SecondFed_variance_lower_bound_printed_counterexample :
    ∃ p : Fin 2 → ℝ, SecondFed_Weights p ∧ ∃ g : Fin 2 → ℝ, ∃ ε B : ℝ,
      0 < ε ∧ (∀ w : ℝ, ε < ‖SecondFed_mean p g‖^2 →
        Real.sqrt (SecondFed_expect p (fun k => ‖g k‖^2)/‖SecondFed_mean p g‖^2) ≤ B) ∧
      SecondFed_expect p (fun k => ‖g k - SecondFed_mean p g‖^2) < B := by
  refine ⟨SecondFed_uniformWeight,SecondFed_uniform_weights 2 (by decide),fun _ => 1,1/2,1,by norm_num, ?_, ?_⟩
  · intro _ h
    norm_num [SecondFed_expect,SecondFed_mean,SecondFed_uniformWeight,Fin.sum_univ_succ,smul_eq_mul,Real.norm_eq_abs]
  · norm_num [SecondFed_expect,SecondFed_mean,SecondFed_uniformWeight,Fin.sum_univ_succ,smul_eq_mul,Real.norm_eq_abs]

theorem SecondFed_nonstationary_equality_in_dissimilarity_footnote :
    ∃ p : Fin 2 → ℝ, SecondFed_Weights p ∧ ∃ g : Fin 2 → ℝ,
      SecondFed_expect p (fun k => ‖g k‖^2) = ‖SecondFed_mean p g‖^2 ∧ SecondFed_mean p g ≠ 0 := by
  refine ⟨SecondFed_uniformWeight,SecondFed_uniform_weights 2 (by decide),fun _ => 1,?_⟩
  norm_num [SecondFed_expect,SecondFed_mean,SecondFed_uniformWeight,Fin.sum_univ_succ,smul_eq_mul,Real.norm_eq_abs]

theorem SecondFed_exact_convex_coefficient_bound (L B : ℝ) (hL : 0 < L) (hB : 1 ≤ B) :
    1/(8*L*B^2) ≤ SecondFed_fullCoefficient L (6*L*B^2) (6*L*B^2) B 0 := by
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hnB := hBp.ne'
  have hZ : 0 < L*B^2 := by positivity
  apply (mul_le_mul_iff_right₀ (a:=L*B^2) hZ).1
  have eq : (L*B^2) * SecondFed_fullCoefficient L (6*L*B^2) (6*L*B^2) B 0 =
      1/6 - 1/(36*B) - 1/72 := by
    unfold SecondFed_fullCoefficient
    field_simp [hL.ne', hnB]
    <;> ring
  rw [eq]
  have he : (L*B^2)*(1/(8*L*B^2)) = 1/8 := by field_simp [hL.ne',hnB] <;> ring
  rw [he]
  have hb : 1/(36*B) ≤ (1/36:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem SecondFed_variance_convex_average (objective moment : ℕ → ℝ) (lower L μ σ ε : ℝ)
    (hL : 0 ≤ L) (hμ : 0 < μ) (he : 0 < ε)
    (hbound : ∀ t, lower ≤ objective t)
    (hstep : ∀ t, objective (t+1) ≤ objective t - moment t/(2*μ) + L*σ^2/μ^2)
    (T : ℕ) (hT : 0 < T) (hMuBudget : 4*L*σ^2 ≤ μ*ε)
    (hTBudget : 4*μ*(objective 0-lower) ≤ ε*(T:ℝ)) :
    (∑ t ∈ Finset.range T, moment t)/(T:ℝ) ≤ ε := by
  let c := L*σ^2/μ^2
  have htel (k : ℕ) : (∑ t ∈ Finset.range k, moment t)/(2*μ) ≤
      objective 0 - objective k + (k:ℝ)*c := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_div, Nat.cast_succ, add_mul, one_mul]
      linarith [show objective (k+1) ≤ objective k - moment k/(2*μ) + c from hstep k]
  have hsum : (∑ t ∈ Finset.range T, moment t) ≤
      2*μ*(objective 0-lower) + (T:ℝ)*(2*μ*c) := by
    have hh := (div_le_iff₀ (by positivity : 0 < 2*μ)).1 (htel T)
    have hl := mul_le_mul_of_nonneg_left (show objective 0-objective T ≤ objective 0-lower by linarith [hbound T])
      (by positivity : 0 ≤ 2*μ)
    nlinarith [hh,hl]
  have hc : 2*μ*c ≤ ε/2 := by
    have eq : 2*μ*c = (2*L*σ^2)/μ := by
      dsimp [c]
      field_simp [hμ.ne']
      <;> ring
    rw [eq, div_le_iff₀ hμ]
    linarith
  apply (div_le_iff₀ (by exact_mod_cast hT : (0:ℝ)<(T:ℝ))).2
  have hcz := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg T : (0:ℝ) ≤ (T:ℝ))
  linarith [hsum,hcz,hTBudget]

theorem SecondFed_variance_convex_exact_schedule (L σ ε : ℝ) (hL : 0 < L) (he : 0 < ε) :
    let μ := 4*L*(1+σ^2/ε)
    0 < μ ∧ 3*L ≤ μ ∧ 4*L*σ^2 ≤ μ*ε := by
  dsimp
  have hh : 0 ≤ σ^2/ε := div_nonneg (sq_nonneg _) he.le
  refine ⟨by positivity, ?_, ?_⟩
  · nlinarith [mul_nonneg hL.le hh]
  · field_simp [he.ne']
    nlinarith [mul_nonneg hL.le he.le]


theorem SecondFed_variance_exact_convex_drift
    {p : theoryI → ℝ} {q : theoryΩ → ℝ} (hp : SecondFed_Weights p) (hq : SecondFed_Weights q)
    (F : theoryE → ℝ) (w : theoryE) (L μ σ : ℝ) (hL : 0 ≤ L) (hμ : 0 < μ)
    (g₀ g₁ d : theoryI → theoryE) (sample : theoryΩ → theoryE)
    (hgSmooth : ∀ i, ‖g₁ i - g₀ i‖ ≤ L*‖d i‖)
    (hd : ∀ i, ‖d i‖ ≤ ‖g₀ i‖/μ)
    (hresidual : ∀ i, μ • d i = -g₁ i)
    (hvar : SecondFed_expect p (fun i => ‖g₀ i-SecondFed_mean p g₀‖^2) ≤ σ^2)
    (hmean : SecondFed_expect q (fun a => ⟪SecondFed_mean p g₀, sample a⟫_ℝ) = ⟪SecondFed_mean p g₀, SecondFed_mean p d⟫_ℝ)
    (hsecond : SecondFed_expect q (fun a => ‖sample a‖^2) ≤ SecondFed_expect p (fun i => ‖d i‖^2))
    (hupper : ∀ a, F (w + sample a) ≤
      F w + ⟪SecondFed_mean p g₀, sample a⟫_ℝ + (L/2)*‖sample a‖^2) :
    SecondFed_expect q (fun a => F (w + sample a)) ≤ F w -
      (1/μ - 3*L/(2*μ^2))*‖SecondFed_mean p g₀‖^2 + L*σ^2/μ^2 := by
  let g := SecondFed_mean p g₀
  let G := ‖g‖
  let M := SecondFed_mean p (fun i => g₁ i-g₀ i)
  let V := G^2+σ^2
  rw [SecondFed_expected_norm_squared_variance hp g₀] at hvar
  have hG : 0 ≤ G := norm_nonneg _
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hgrad : SecondFed_expect p (fun i => ‖g₀ i‖^2) ≤ V := by dsimp only [V,G,g]; linarith
  have hgradnorm : SecondFed_expect p (fun i => ‖g₀ i‖) ≤ Real.sqrt V :=
    (Real.le_sqrt_of_sq_le (SecondFed_weighted_cauchy hp (fun i => ‖g₀ i‖))).trans (Real.sqrt_le_sqrt hgrad)
  have hM : ‖M‖ ≤ (L/μ)*Real.sqrt V := by
    calc
      _ ≤ SecondFed_expect p (fun i => ‖g₁ i - g₀ i‖) := SecondFed_mean_norm_le hp _
      _ ≤ SecondFed_expect p (fun i => (L/μ)*‖g₀ i‖) := by
        apply SecondFed_expect_mono hp
        intro i
        exact (hgSmooth i).trans
          (by convert
            mul_le_mul_of_nonneg_left (hd i) hL using 1 <;> ring)
      _ = (L/μ)*SecondFed_expect p (fun i => ‖g₀ i‖) := SecondFed_expect_scale p _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hgradnorm (div_nonneg hL hμ.le)
  have hMfirst : -⟪g,M⟫_ℝ ≤ (L/μ)*(G^2 + σ^2/2) := by
    have hh : G * Real.sqrt V ≤ G^2 + σ^2/2 := by
      have hss : (Real.sqrt V)^2 = G^2+σ^2 := Real.sq_sqrt hV
      nlinarith [sq_nonneg (G-Real.sqrt V)]
    calc
      _ ≤ |⟪g,M⟫_ℝ| := neg_le_abs _
      _ ≤ G*‖M‖ := abs_real_inner_le_norm _ _
      _ ≤ G*((L/μ)*Real.sqrt V) := mul_le_mul_of_nonneg_left hM hG
      _ = (L/μ)*(G*Real.sqrt V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (div_nonneg hL hμ.le)
  have heq : μ • SecondFed_mean p d = -(g+M) := by
    have h := SecondFed_mean_update_identity (p := p) μ d g₀ g₁ (fun _ => (0:theoryE))
      (fun i => by rw [zero_sub]; exact hresidual i)
    simpa only [sub_zero] using h
  have hlin : ⟪g,SecondFed_mean p d⟫_ℝ ≤ -G^2/μ + (L/μ^2)*(G^2+σ^2/2) := by
    have hh : ⟪g,SecondFed_mean p d⟫_ℝ ≤ (-G^2+(L/μ)*(G^2+σ^2/2))/μ := by
      apply (le_div_iff₀ hμ).2
      rw [mul_comm, ← real_inner_smul_right, heq, inner_neg_right, inner_add_right,
        real_inner_self_eq_norm_sq]
      change -(G^2+⟪g,M⟫_ℝ) ≤ _
      linarith
    have hr : (-G^2+(L/μ)*(G^2+σ^2/2))/μ = -G^2/μ+(L/μ^2)*(G^2+σ^2/2) := by
      field_simp [hμ.ne']
      <;> ring
    exact hh.trans_eq hr
  have hsample : SecondFed_expect q (fun a => ‖sample a‖^2) ≤ (1/μ^2)*V := by
    refine hsecond.trans ?_
    calc
      _ ≤ SecondFed_expect p (fun i => (‖g₀ i‖/μ)^2) := SecondFed_expect_mono hp
        (fun i => pow_le_pow_left₀ (norm_nonneg _) (hd i) _)
      _ = (1/μ^2)*SecondFed_expect p (fun i => ‖g₀ i‖^2) := by
        have eq : ∀ i : theoryI, (‖g₀ i‖/μ)^2 = (1/μ^2)*‖g₀ i‖^2 := by
          intro i
          rw [div_pow, one_div, div_eq_mul_inv, mul_comm]
        simp_rw [eq]
        exact SecondFed_expect_scale p _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hgrad (by positivity)
  calc
    _ ≤ SecondFed_expect q (fun a => F w + ⟪g, sample a⟫_ℝ + (L/2)*‖sample a‖^2) := SecondFed_expect_mono hq hupper
    _ = F w + ⟪g,SecondFed_mean p d⟫_ℝ + (L/2)*SecondFed_expect q (fun a => ‖sample a‖^2) := by
      rw [SecondFed_expect_add, SecondFed_expect_add, SecondFed_expect_const hq, SecondFed_expect_scale]
      exact congrArg (fun c => F w+c+(L/2)*SecondFed_expect q (fun a => ‖sample a‖^2)) hmean
    _ ≤ F w + (-G^2/μ + (L/μ^2)*(G^2+σ^2/2)) + (L/2)*((1/μ^2)*V) :=
      add_le_add (add_le_add_right hlin (F w))
        (mul_le_mul_of_nonneg_left hsample (div_nonneg hL (by norm_num)))
    _ = _ := by
      dsimp [V,G,g]
      ring

theorem SecondFed_variance_exact_convex_relaxation (L μ σ G incumbent : ℝ) (hμ : 0 < μ)
    (hs : 3*L ≤ μ) :
    incumbent - (1/μ - 3*L/(2*μ^2))*G^2 + L*σ^2/μ^2 ≤
      incumbent - G^2/(2*μ) + L*σ^2/μ^2 := by
  have hcoef : 1/(2*μ) ≤ 1/μ - 3*L/(2*μ^2) := by
    have hq : (3*L)/(2*μ^2) ≤ μ/(2*μ^2) :=
      div_le_div_of_nonneg_right hs (by positivity)
    have eq : μ/(2*μ^2) = 1/(2*μ) := by
      field_simp [hμ.ne']
      <;> ring
    rw [eq] at hq
    linarith [show 1/μ = 2*(1/(2*μ)) by ring]
  have hh := mul_le_mul_of_nonneg_right hcoef (sq_nonneg G)
  linarith [show (1/(2*μ))*G^2 = G^2/(2*μ) by ring]

theorem SecondFed_existence_of_positive_iteration_budget (a ε : ℝ) (ha : 0 ≤ a) (he : 0 < ε) :
    ∃ T : ℕ, 0 < T ∧ a ≤ ε*(T:ℝ) ∧ (T:ℝ) ≤ 2+a/ε := by
  let q := a/ε
  have hq : 0 ≤ q := div_nonneg ha he.le
  refine ⟨⌈q⌉₊+1,Nat.succ_pos _,?_,?_⟩
  · have hh : q ≤ (⌈q⌉₊ : ℝ) := Nat.le_ceil q
    have hh' : q ≤ ((⌈q⌉₊+1 : ℕ) : ℝ) := by norm_num; linarith
    dsimp [q] at hh'
    calc
      a ≤ ((⌈q⌉₊+1:ℕ):ℝ)*ε := (div_le_iff₀ he).1 hh'
      _ = _ := by ring
  · have hh := Nat.ceil_lt_add_one hq
    rw [Nat.cast_add, Nat.cast_one]
    change (⌈q⌉₊:ℝ) + 1 ≤ 2+q
    linarith


theorem SecondFed_corollary_seven_exact_boundary_coefficient (L B : ℝ)
    (hL : 0 < L) (hB : 1 ≤ B) :
    SecondFed_rho L (6*L*B^2) (6*L*B^2) B 0 (4*B^2) < 1/(24*L*B^2) := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hm : 0 < 6*L*B^2 := by positivity
  have hv : 0 < L*B^2 := by positivity
  have hsK : Real.sqrt (4*B^2) = 2*B := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), Real.sqrt_sq hBp.le]
    rw [show Real.sqrt (4:ℝ) = 2 by
      convert Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2) using 1 <;> norm_num]
  have hs₂ : (4/3:ℝ) < Real.sqrt 2 := by
    have hn := Real.sqrt_nonneg (2:ℝ)
    have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    by_contra! hw
    nlinarith [sq_nonneg ((4/3:ℝ) - Real.sqrt 2),
      mul_nonneg hn (sub_nonneg.mpr hw)]
  have nonneg₁ : 0 ≤ L*B/(6*L*B^2*(6*L*B^2)) := by positivity
  have nonneg₂ : 0 ≤ L*B^2/((6*L*B^2)^2*(4*B^2)) * (2*Real.sqrt (2*(4*B^2))+2) := by
    positivity
  have comparison :
      SecondFed_rho L (6*L*B^2) (6*L*B^2) B 0 (4*B^2) ≤
        1/(6*L*B^2) - B*Real.sqrt 2/((6*L*B^2)*(2*B)) - L*B^2/(2*(6*L*B^2)^2) := by
    unfold SecondFed_rho SecondFed_fullCoefficient SecondFed_samplingPenalty
    rw [hsK]
    ring_nf at nonneg₁ nonneg₂ ⊢
    linarith
  apply lt_of_le_of_lt comparison
  apply (mul_lt_mul_iff_right₀ (a:=L*B^2) hv).1
  have eq :
      (L*B^2)*(1/(6*L*B^2)-B*Real.sqrt 2/(6*L*B^2*(2*B))-L*B^2/(2*(6*L*B^2)^2)) =
        1/6 - Real.sqrt 2 / 12 - 1/72 := by
    field_simp [hL.ne', hBp.ne']
    <;> ring
  rw [eq, show (L*B^2)*(1/(24*L*B^2)) = (1/24:ℝ) by field_simp [hL.ne',hBp.ne']]
  linarith

theorem SecondFed_stochastic_gradient_matching_drift
    {q : theoryΩ → ℝ} (hq : SecondFed_Weights q) (F : theoryE → ℝ) (w g : theoryE) (a : theoryΩ → theoryE)
    (L μ σ : ℝ) (hL : 0 ≤ L) (hμ : 0 < μ) (hμL : 3*L ≤ μ)
    (hmean : SecondFed_expect q (fun j => ⟪g,a j⟫_ℝ) = ‖g‖^2)
    (hmoment : SecondFed_expect q (fun j => ‖a j‖^2) ≤ ‖g‖^2+σ^2)
    (hupper : ∀ j, F (w+(-1/μ) • a j) ≤
      F w + ⟪g,(-1/μ) • a j⟫_ℝ + (L/2)*‖(-1/μ) • a j‖^2) :
    SecondFed_expect q (fun j => F (w+(-1/μ) • a j)) ≤ F w - ‖g‖^2/(2*μ) + L*σ^2/μ^2 := by
  let G := ‖g‖
  have heq (j : theoryΩ) : F w + ⟪g,(-1/μ) • a j⟫_ℝ + (L/2)*‖(-1/μ) • a j‖^2 =
      F w + (-1/μ) * ⟪g,a j⟫_ℝ + (L/(2*μ^2))*‖a j‖^2 := by
    rw [real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have hc : L/(2*μ^2) ≤ 1/(2*μ) := by
    have hLμ : L ≤ μ := by linarith
    calc
      _ ≤ μ/(2*μ^2) := div_le_div_of_nonneg_right hLμ (by positivity)
      _ = _ := by field_simp [hμ.ne'] <;> ring
  calc
    _ ≤ SecondFed_expect q (fun j => F w + (-1/μ)*⟪g,a j⟫_ℝ + (L/(2*μ^2))*‖a j‖^2) :=
      SecondFed_expect_mono hq (fun j => (hupper j).trans_eq (heq j))
    _ = F w - G^2/μ + (L/(2*μ^2))*SecondFed_expect q (fun j => ‖a j‖^2) := by
      rw [SecondFed_expect_add, SecondFed_expect_add, SecondFed_expect_const hq, SecondFed_expect_scale, SecondFed_expect_scale, hmean]
      dsimp [G]
      ring
    _ ≤ F w - G^2/μ + (L/(2*μ^2))*(G^2+σ^2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hmoment (by positivity)) _
    _ ≤ _ := by
      have hg := mul_le_mul_of_nonneg_right hc (sq_nonneg G)
      have hσ : 0 ≤ (L/(2*μ^2))*σ^2 := by positivity
      change _ ≤ F w - G^2/(2*μ) + L*σ^2/μ^2
      linarith [show (1/(2*μ))*G^2 = G^2/(2*μ) by ring,
        show G^2/μ = 2*(G^2/(2*μ)) by ring,
        show L*σ^2/μ^2 = 2*((L/(2*μ^2))*σ^2) by ring]



open scoped BigOperators
open Finset


structure FedProxEmpirical_DatasetSummary where
  devices : ℕ
  samples : ℕ
  shownMean : ℕ
  shownStddev : ℕ
deriving DecidableEq, Repr

-- PDF p. 8, Table 1. Keep integer entries as printed.
noncomputable def FedProxEmpirical_tableOne : List FedProxEmpirical_DatasetSummary :=
  [⟨1000,69035,69,106⟩, ⟨200,18345,92,159⟩,
   ⟨143,517106,3616,6808⟩, ⟨772,40783,53,32⟩]

-- The counts imply the shown means if the means are rounded
-- to the nearest integer. This does not constrain the stdev column.
noncomputable def FedProxEmpirical_shownMeanCompatible (row : FedProxEmpirical_DatasetSummary) : Prop :=
  0 < row.devices ∧
  |(row.samples : ℚ) / row.devices - row.shownMean| < 1/2

theorem FedProxEmpirical_tableOneMeans : ∀ row ∈ FedProxEmpirical_tableOne, FedProxEmpirical_shownMeanCompatible row := by
  intro row h
  simp only [FedProxEmpirical_tableOne, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> subst row <;>
    norm_num [FedProxEmpirical_shownMeanCompatible, abs_lt]

noncomputable def FedProxEmpirical_expected {N : ℕ} (p a : Fin N → ℝ) : ℝ := ∑ k, p k * a k

noncomputable def FedProxEmpirical_globalLoss {N : ℕ} (p : Fin N → ℝ)
    (localLoss : Fin N → ℝ → ℝ) (w : ℝ) : ℝ :=
  FedProxEmpirical_expected p (fun k => localLoss k w)

noncomputable def FedProxEmpirical_gradientVariance {N : ℕ} (p : Fin N → ℝ)
    (localLoss : Fin N → ℝ → ℝ) (w : ℝ) : ℝ :=
  FedProxEmpirical_expected p (fun k => (deriv (localLoss k) w - deriv (FedProxEmpirical_globalLoss p localLoss) w)^2)

noncomputable def FedProxEmpirical_localDissimilarity {N : ℕ} (p : Fin N → ℝ)
    (localLoss : Fin N → ℝ → ℝ) (w : ℝ) : ℝ :=
  Real.sqrt (FedProxEmpirical_expected p (fun k => (deriv (localLoss k) w)^2) /
    (deriv (FedProxEmpirical_globalLoss p localLoss) w)^2)

noncomputable def FedProxEmpirical_variancePrintedSection53 : Prop :=
  ∀ (N : ℕ) (p : Fin N → ℝ) (localLoss : Fin N → ℝ → ℝ) (ε B : ℝ),
    (∀ k, 0 ≤ p k) → (∑ k, p k) = 1 →
    (∀ k, Differentiable ℝ (localLoss k)) →
    0 < ε →
    (∀ w, ε < (deriv (FedProxEmpirical_globalLoss p localLoss) w)^2 → FedProxEmpirical_localDissimilarity p localLoss w ≤ B) →
    ∀ w, ε < (deriv (FedProxEmpirical_globalLoss p localLoss) w)^2 → B ≤ FedProxEmpirical_gradientVariance p localLoss w

theorem FedProxEmpirical_refuteVariancePrintedSection53 : ¬ FedProxEmpirical_variancePrintedSection53 := by
  intro h
  let p : Fin 2 → ℝ := fun _ => 1/2
  let localLoss : Fin 2 → ℝ → ℝ := fun _ x => x
  have hp : (∑ k, p k) = 1 := by norm_num [p, Fin.sum_univ_succ]
  have hglobal : FedProxEmpirical_globalLoss p localLoss = id := by
    funext w
    simp only [FedProxEmpirical_globalLoss, FedProxEmpirical_expected, localLoss, id_eq]
    rw [← Finset.sum_mul, hp, one_mul]
  have dg (w : ℝ) : deriv (FedProxEmpirical_globalLoss p localLoss) w = 1 := by
    rw [hglobal]
    exact (hasDerivAt_id w).deriv
  have dk (k : Fin 2) (w : ℝ) : deriv (localLoss k) w = 1 := (hasDerivAt_id w).deriv
  have hbound : ∀ w, (1/2 : ℝ) < (deriv (FedProxEmpirical_globalLoss p localLoss) w)^2 →
      FedProxEmpirical_localDissimilarity p localLoss w ≤ 1 := by
    intro w _
    simp [FedProxEmpirical_localDissimilarity, FedProxEmpirical_expected, dg, dk, hp]
  have c := h 2 p localLoss (1/2) 1 (fun _ => by norm_num [p]) hp
    (fun _ => differentiable_id) (by norm_num) hbound 0 (by norm_num [dg])
  norm_num [FedProxEmpirical_gradientVariance, FedProxEmpirical_expected, dg, dk] at c

noncomputable def FedProxEmpirical_included {N : ℕ} (S : Finset (Fin N)) (k : Fin N) : ℝ :=
  if k ∈ S then 1 else 0

theorem FedProxEmpirical_totalInclusionMass {N : ℕ} (S : Finset (Fin N)) :
    (∑ k, FedProxEmpirical_included S k) = S.card := by
  classical
  simp [FedProxEmpirical_included]

theorem FedProxEmpirical_printedSubsetInclusionObstruction {N K : ℕ} (S : Finset (Fin N))
    (size : S.card = K) (p : Fin N → ℝ) (total : (∑ k, p k) = 1)
    (hit : ∀ k, p k = FedProxEmpirical_included S k) : K = 1 := by
  have hh : (K : ℝ) = 1 := by
    rw [← total, ← size, ← FedProxEmpirical_totalInclusionMass]
    exact Finset.sum_congr rfl (fun k _ => (hit k).symm)
  exact_mod_cast hh

-- A finite ensemble of subsets with probability masses, and exactly K
-- participants in every possible outcome.
theorem FedProxEmpirical_ensembleInclusionMass {N outcomes K : ℕ} (S : Fin outcomes → Finset (Fin N))
    (mass : Fin outcomes → ℝ) (sizes : ∀ a, (S a).card = K) (tm : (∑ a, mass a) = 1) :
    (∑ k, ∑ a, mass a * FedProxEmpirical_included (S a) k) = (K : ℝ) := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, FedProxEmpirical_totalInclusionMass, sizes]
  rw [← Finset.sum_mul, tm, one_mul]

-- PDF p. 8 defines the interval as [1,E] and PDF p. 21 fixes E=1.
theorem FedProxEmpirical_oneEpochClosedRange {assigned : ℕ} (lower : 1 ≤ assigned) (upper : assigned ≤ 1) :
    assigned = 1 := le_antisymm upper lower

-- Separate source-code check. randint(1,E) uses [1,E), including at E=1.
theorem FedProxEmpirical_oneEpochHalfOpenDrawImpossible : ¬ ∃ assigned : ℕ, 1 ≤ assigned ∧ assigned < 1 := by
  omega

noncomputable def FedProxEmpirical_plottedStragglerCounts : List ℕ := [0,5,9]

theorem FedProxEmpirical_plottedPercentagesAreCounts : ∀ x ∈ FedProxEmpirical_plottedStragglerCounts,
    x * 100 = 10 * 0 ∨ x * 100 = 10 * 50 ∨ x * 100 = 10 * 90 := by
  intro x h
  simp only [FedProxEmpirical_plottedStragglerCounts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> subst x <;> norm_num

noncomputable def FedProxEmpirical_fiveConsecutiveDecreases (loss : ℕ → ℝ) (r : ℕ) : Prop :=
  5 ≤ r ∧ ∀ j, r-5 ≤ j → j < r → loss (j+1) < loss j

noncomputable def FedProxEmpirical_followsMuRules (loss μ : ℕ → ℝ) : Prop :=
  (∀ r, loss r < loss (r+1) → μ (r+1) = μ r + (1/10 : ℝ)) ∧
  (∀ r, FedProxEmpirical_fiveConsecutiveDecreases loss (r+1) → μ (r+1) = μ r - (1/10 : ℝ))

noncomputable def FedProxEmpirical_muSchedule (loss : ℕ → ℝ) (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | r+1 => by
    classical
    exact if loss r < loss (r+1) then FedProxEmpirical_muSchedule loss initial r + 1/10
      else if FedProxEmpirical_fiveConsecutiveDecreases loss (r+1) then FedProxEmpirical_muSchedule loss initial r - 1/10
      else FedProxEmpirical_muSchedule loss initial r

theorem FedProxEmpirical_followsPrintedMuRules (loss : ℕ → ℝ) (initial : ℝ) :
    FedProxEmpirical_followsMuRules loss (FedProxEmpirical_muSchedule loss initial) := by
  classical
  refine ⟨?_, ?_⟩
  · intro r hincrease
    simp [FedProxEmpirical_muSchedule, hincrease]
  · intro r hdecreases
    have hlast : loss (r+1) < loss r := hdecreases.2 r (by omega) (by omega)
    simp [FedProxEmpirical_muSchedule, hlast.not_gt, hdecreases]

theorem FedProxEmpirical_printedMuInitialisations (iidLoss : ℕ → ℝ) (variedLoss : Fin 3 → ℕ → ℝ) :
    ∃ iid : ℕ → ℝ, ∃ varied : Fin 3 → ℕ → ℝ,
      iid 0 = 1 ∧ (∀ k, varied k 0 = 0) ∧
      FedProxEmpirical_followsMuRules iidLoss iid ∧ (∀ k, FedProxEmpirical_followsMuRules (variedLoss k) (varied k)) := by
  refine ⟨FedProxEmpirical_muSchedule iidLoss 1, fun k => FedProxEmpirical_muSchedule (variedLoss k) 0, rfl, fun _ => rfl, ?_, ?_⟩
  · exact FedProxEmpirical_followsPrintedMuRules iidLoss 1
  · intro k
    exact FedProxEmpirical_followsPrintedMuRules (variedLoss k) 0

noncomputable def FedProxEmpirical_lossStopEvent (loss : ℕ → ℝ) (cutoff t : ℕ) : Prop :=
  (1 ≤ t ∧ |loss t-loss (t-1)| < (1/10000 : ℝ)) ∨
  (10 ≤ t ∧ 1 < loss t-loss (t-10)) ∨ t = cutoff

theorem FedProxEmpirical_earliestLossStop (loss : ℕ → ℝ) (cutoff : ℕ) :
    ∃ t, t ≤ cutoff ∧ FedProxEmpirical_lossStopEvent loss cutoff t ∧
      ∀ j < t, ¬ FedProxEmpirical_lossStopEvent loss cutoff j := by
  classical
  let target := fun t => FedProxEmpirical_lossStopEvent loss cutoff t
  have hex : ∃ t, target t := ⟨cutoff, Or.inr (Or.inr rfl)⟩
  exact ⟨Nat.find hex, Nat.find_min' hex (Or.inr (Or.inr rfl)), Nat.find_spec hex,
    fun _ h => Nat.find_min hex h⟩

noncomputable def FedProxEmpirical_averageAbsoluteAccuracyGain (n : ℕ)
    (fedProx fedAvg : Fin n → ℝ) : ℝ :=
  (∑ i, (fedProx i - fedAvg i)) / n



-- PDF pp. 4, 8–10. SGD random minibatches are parameters to the
-- stochastic gradient. The same minibatches can be used in both runs.
noncomputable def FedProxEmpirical_proxSgdStep {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : ℕ → V → V) (center : V) (η μ : ℝ) (epoch : ℕ) (w : V) : V :=
  w - η • (g epoch w + μ • (w - center))

noncomputable def FedProxEmpirical_sgdLocal {V : Type*} (step : ℕ → V → V) : ℕ → V → V
  | 0, w => w
  | r+1, w => step r (FedProxEmpirical_sgdLocal step r w)

theorem FedProxEmpirical_ordinarySgdWhenZeroProx {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : ℕ → V → V) (center : V) (η : ℝ) (epochs : ℕ) :
    FedProxEmpirical_sgdLocal (FedProxEmpirical_proxSgdStep g center η 0) epochs center =
      FedProxEmpirical_sgdLocal (fun r w => w - η • g r w) epochs center := by
  induction epochs with
  | zero => rfl
  | succ r ih => simp only [FedProxEmpirical_sgdLocal, ih, FedProxEmpirical_proxSgdStep, zero_smul, add_zero]

noncomputable def FedProxEmpirical_weightedServerUpdate {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Finset (Fin N)) (observations : Fin N → ℕ) (w : Fin N → V) : V :=
  (∑ k ∈ S, (observations k : ℝ))⁻¹ • ∑ k ∈ S, (observations k : ℝ) • w k

theorem FedProxEmpirical_noStragglerSameWeightedSetup {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Finset (Fin N)) (observations : Fin N → ℕ)
    (g : Fin N → ℕ → V → V) (w : V) (η : ℝ) (epochs : Fin N → ℕ) :
    FedProxEmpirical_weightedServerUpdate S observations
      (fun k => FedProxEmpirical_sgdLocal (FedProxEmpirical_proxSgdStep (g k) w η 0) (epochs k) w) =
    FedProxEmpirical_weightedServerUpdate S observations
      (fun k => FedProxEmpirical_sgdLocal (fun r v => v - η • g k r v) (epochs k) w) := by
  congr 1
  funext k
  exact FedProxEmpirical_ordinarySgdWhenZeroProx (g k) w η (epochs k)

noncomputable def FedProxEmpirical_syntheticNonIidPairs : List (ℚ × ℚ) := [(0,0),(1/2,1/2),(1,1)]

noncomputable def FedProxEmpirical_iidCovariance (i j : Fin 60) : ℝ :=
  if i = j then Real.rpow (i.val + 1 : ℝ) (-(6/5 : ℝ)) else 0

theorem FedProxEmpirical_iidCovarianceIsPositiveDiagonal : (∀ j, 0 < FedProxEmpirical_iidCovariance j j) ∧
    (∀ i j, i ≠ j → FedProxEmpirical_iidCovariance i j = 0) := by
  constructor
  · intro j
    simp [FedProxEmpirical_iidCovariance]
    positivity
  · intro i j h
    simp [FedProxEmpirical_iidCovariance, h]

structure FedProxEmpirical_ExperimentSettings where
  selectedDevices : ℕ
  batchSize : ℕ
  trainFraction : ℚ
  testFraction : ℚ
  learningRates : List ℚ
  tensorflowVersion : ℕ × ℕ × ℕ
  cpus : ℕ
  gpus : ℕ
deriving DecidableEq, Repr

-- PDF p. 18. Learning rates follow synthetic, MNIST, FEMNIST,
-- Shakespeare and Sent140 in that order.
noncomputable def FedProxEmpirical_implementationSettings : FedProxEmpirical_ExperimentSettings :=
  ⟨10,10,4/5,1/5,[1/100,3/100,3/1000,4/5,3/10],(1,10,1),2,8⟩

theorem FedProxEmpirical_implementationSettingsConsistency :
    FedProxEmpirical_implementationSettings.trainFraction + FedProxEmpirical_implementationSettings.testFraction = 1 ∧
    ∀ eta ∈ FedProxEmpirical_implementationSettings.learningRates, 0 < eta := by
  simp [FedProxEmpirical_implementationSettings]
  norm_num

theorem FedProxEmpirical_alphaBetaTable :
    (0,0) ∈ FedProxEmpirical_syntheticNonIidPairs ∧ ((1/2 : ℚ),1/2) ∈ FedProxEmpirical_syntheticNonIidPairs ∧
    (1,1) ∈ FedProxEmpirical_syntheticNonIidPairs := by
  simp [FedProxEmpirical_syntheticNonIidPairs]


open scoped BigOperators InnerProductSpace
open Finset


abbrev ClientVector (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure FedWeights (I : Type*) [Fintype I] where
  weight : I → ℝ
  nonnegative : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

variable {I J : Type*} [Fintype I] [Fintype J]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def fedMean (p : FedWeights I) (v : I → V) : V := ∑ i, p.weight i • v i

noncomputable def fedExpect (p : FedWeights I) (x : I → ℝ) : ℝ := ∑ i, p.weight i * x i

noncomputable def fedGlobal (p : FedWeights I) (F : I → V → ℝ) (w : V) := fedExpect p (fun i => F i w)

noncomputable def fedGradient (F : V → ℝ) (g : V → V) : Prop :=
  ∀ w, HasFDerivAt F (innerSL ℝ (g w)) w

noncomputable def fedProx (F : V → ℝ) (μ : ℝ) (z w : V) := F w + μ / 2 * ‖w-z‖ ^ 2

noncomputable def fedProxGrad (g : V → V) (μ : ℝ) (z w : V) := g w + μ • (w-z)

noncomputable def fedInexact (g : V → V) (μ γ : ℝ) (z w : V) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧ ‖fedProxGrad g μ z w‖ ≤ γ * ‖fedProxGrad g μ z z‖

noncomputable def fedSquare (p : FedWeights I) (v : I → V) := fedExpect p (fun i => ‖v i‖ ^ 2)

noncomputable def fedVariance (p : FedWeights I) (v : I → V) :=
  fedExpect p (fun i => ‖v i-fedMean p v‖ ^ 2)

noncomputable def fedBLocal (p : FedWeights I) (v : I → V) (B : ℝ) : Prop :=
  fedSquare p v ≤ ‖fedMean p v‖ ^ 2 * B ^ 2

noncomputable def fedBValue (p : FedWeights I) (v : I → V) : Option ℝ :=
  if fedSquare p v = ‖fedMean p v‖ ^ 2 then some 1
  else if ‖fedMean p v‖ ≠ 0 then some (Real.sqrt (fedSquare p v / ‖fedMean p v‖ ^ 2))
  else none

noncomputable def fedBounded (p : FedWeights I) (g : I → V → V) (ε : ℝ) : Prop :=
  0 < ε ∧ ∃ Bε : ℝ, ∀ w, ε < ‖fedMean p (fun i => g i w)‖ ^ 2 →
    ∃  b, fedBValue p (fun i => g i w) = some b ∧ b ≤ Bε

lemma fedExpectConst (p : FedWeights I) (a : ℝ) : fedExpect p (fun _ => a) = a := by
  simp [fedExpect, ← Finset.sum_mul, p.total]

lemma fedMeanConst (p : FedWeights I) (a : V) : fedMean p (fun _ => a) = a := by
  simp [fedMean, ← Finset.sum_smul, p.total]

lemma fedExpectMono (p : FedWeights I) {x y : I → ℝ} (h : ∀ i, x i ≤ y i) :
    fedExpect p x ≤ fedExpect p y := by
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonnegative i))

lemma fedExpectNonneg (p : FedWeights I) {x : I → ℝ} (h : ∀ i, 0 ≤ x i) :
    0 ≤ fedExpect p x := summationNonneg where
  summationNonneg := sum_nonneg fun i _ => mul_nonneg (p.nonnegative i) (h i)

lemma fedExpectAdd (p : FedWeights I) (x y : I → ℝ) :
    fedExpect p (fun i => x i + y i) = fedExpect p x + fedExpect p y := by
  simp only [fedExpect, mul_add, sum_add_distrib]

lemma fedExpectSub (p : FedWeights I) (x y : I → ℝ) :
    fedExpect p (fun i => x i - y i) = fedExpect p x - fedExpect p y := by
  simp only [fedExpect, mul_sub, sum_sub_distrib]

lemma fedExpectScale (p : FedWeights I) (a : ℝ) (x : I → ℝ) :
    fedExpect p (fun i => a*x i) = a*fedExpect p x := by
  unfold fedExpect
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

lemma fedMeanSub (p : FedWeights I) (x y : I → V) :
    fedMean p (fun i => x i - y i) = fedMean p x - fedMean p y := by
  simp only [fedMean, smul_sub, sum_sub_distrib]

lemma fedMeanScale (p : FedWeights I) (a : ℝ) (x : I → V) :
    fedMean p (fun i => a • x i) = a • fedMean p x := by
  unfold fedMean
  rw [smul_sum]
  exact sum_congr rfl (fun _ _ => smul_comm _ _ _)

lemma fedMeanLeftInner (p : FedWeights I) (x : I → V) (y : V) :
    ⟪fedMean p x, y⟫_ℝ = fedExpect p (fun i => ⟪x i,y⟫_ℝ) := by
  simp [fedMean, fedExpect, sum_inner, real_inner_smul_left]

lemma fedMeanRightInner (p : FedWeights I) (x : I → V) (y : V) :
    ⟪y, fedMean p x⟫_ℝ = fedExpect p (fun i => ⟪y,x i⟫_ℝ) := by
  simp [fedMean, fedExpect, inner_sum, real_inner_smul_right]

lemma fedMeanNorm (p : FedWeights I) (v : I → V) :
    ‖fedMean p v‖ ≤ fedExpect p (fun i => ‖v i‖) := by
  unfold fedMean fedExpect
  have bound := norm_sum_le (s := univ) (fun i => p.weight i • v i)
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p.nonnegative _)] using bound

lemma fedExpectSquare (p : FedWeights I) (x : I → ℝ) :
    (fedExpect p x)^2 ≤ fedExpect p (fun i => x i ^ 2) := by
  let m := fedExpect p x
  have h := fedExpectNonneg p (x := fun i => (x i-m)^2) (fun _ => sq_nonneg _)
  have eq : fedExpect p (fun i => (x i-m)^2) =
      fedExpect p (fun i => x i^2 - (2*m)*x i + m^2) := by
    apply congrArg (fedExpect p)
    funext i
    ring
  rw [eq, fedExpectAdd, fedExpectSub, fedExpectScale, fedExpectConst] at h
  change m^2 ≤ _
  change 0 ≤ fedExpect p (fun i => x i^2) - 2*m*m + m^2 at h
  nlinarith

lemma fedExpectedNormSqrt (p : FedWeights I) (v : I → V) :
    fedExpect p (fun i => ‖v i‖) ≤ Real.sqrt (fedSquare p v) := by
  have hn : 0 ≤ fedSquare p v := fedExpectNonneg p (fun _ => sq_nonneg _)
  have hs := fedExpectSquare p (fun i => ‖v i‖)
  apply (Real.le_sqrt (fedExpectNonneg p (fun _ => norm_nonneg _)) hn).mpr
  exact hs

lemma fedSqMean (p : FedWeights I) (v : I → V) : ‖fedMean p v‖ ^ 2 ≤ fedSquare p v := by
  have h := (fedMeanNorm p v).trans (fedExpectedNormSqrt p v)
  have hn : 0 ≤ fedSquare p v := fedExpectNonneg p (fun _ => sq_nonneg _)
  exact (Real.le_sqrt (norm_nonneg _) hn).1 h

lemma fedVarianceIdentity (p : FedWeights I) (v : I → V) :
    fedVariance p v = fedSquare p v - ‖fedMean p v‖^2 := by
  let c := fedMean p v
  have eq : ∀ i, ‖v i - c‖^2 = ‖v i‖^2 - 2 * ⟪v i, c⟫_ℝ + ‖c‖^2 := by
    intro i
    rw [norm_sub_sq_real] <;> ring
  change fedExpect p (fun i => ‖v i-c‖^2) = fedExpect p (fun i => ‖v i‖^2) - ‖c‖^2
  have eqfun : (fun i => ‖v i-c‖^2) = (fun i => ‖v i‖^2 - 2*⟪v i,c⟫_ℝ + ‖c‖^2) := funext eq
  rw [eqfun, fedExpectAdd, fedExpectSub, fedExpectScale, fedExpectConst, ← fedMeanLeftInner]
  change _ - 2 * ⟪c,c⟫_ℝ + ‖c‖^2 = _
  rw [real_inner_self_eq_norm_sq]
  ring

lemma fedScaleBound (p : FedWeights I) (v : I → V) {B : ℝ} (hB : 0 ≤ B)
    (hl : fedBLocal p v B) : fedExpect p (fun i => ‖v i‖) ≤ B*‖fedMean p v‖ := by
  apply (fedExpectedNormSqrt p v).trans
  apply (Real.sqrt_le_left (mul_nonneg hB (norm_nonneg _))).mpr
  simpa [fedBLocal, mul_pow, mul_comm] using hl

lemma fedProxGradBase (g : V → V) (μ : ℝ) (w : V) : fedProxGrad g μ w w = g w := by
  simp [fedProxGrad]

lemma fedDissimilarWitness (p : FedWeights I) (v : I → V) {B : ℝ} (b : 0 ≤ B)
    (hb : fedBLocal p v B) (h : ‖fedMean p v‖ ≠ 0) :
    Real.sqrt (fedSquare p v / ‖fedMean p v‖^2) ≤ B := by
  apply (Real.sqrt_le_left b).2
  exact (div_le_iff₀ (sq_pos_of_ne_zero h)).2 (by simpa [fedBLocal,mul_comm] using hb)

lemma fedGlobalDerivative (p : FedWeights I) (F : I → V → ℝ) (g : I → V → V)
    (h : ∀ i, fedGradient (F i) (g i)) : fedGradient (fedGlobal p F) (fun w => fedMean p (fun i => g i w)) := by
  intro w
  have each (i : I) : HasFDerivAt (fun z => p.weight i * F i z)
      (p.weight i • innerSL ℝ (g i w)) w := (h i w).const_mul _
  have hh := HasFDerivAt.sum (u := Finset.univ) (fun i _ => each i)
  have value : (∑ i, fun z => p.weight i * F i z) = fedGlobal p F := by
    funext v
    simp [fedGlobal, fedExpect]
  have linear : (∑ i, p.weight i • innerSL ℝ (g i w)) =
      innerSL ℝ (fedMean p (fun i => g i w)) := by
    ext v
    simp [fedMean, sum_inner, real_inner_smul_left]
  rw [value,linear] at hh
  exact hh

lemma fedProxDerivative (F : V → ℝ) (g : V → V) (h : fedGradient F g) (μ : ℝ) (z w : V) :
    HasFDerivAt (fedProx F μ z) (innerSL ℝ (fedProxGrad g μ z w)) w := by
  have hlin : HasFDerivAt (fun u : V => u-z) (ContinuousLinearMap.id ℝ V) w :=
    (hasFDerivAt_id w).sub_const z
  have hsq : HasFDerivAt (fun u : V => ‖u-z‖ ^ 2)
      (2 • innerSL ℝ (w-z)) w := by
    simpa using hlin.norm_sq
  have hh := (h w).add (hsq.const_mul (μ/2))
  have linear : innerSL ℝ (g w) + (μ/2) • (2 • innerSL ℝ (w-z)) =
      innerSL ℝ (fedProxGrad g μ z w) := by
    ext v
    simp [fedProxGrad, real_inner_smul_left, inner_add_left] <;> ring
  rw [linear] at hh
  exact hh


noncomputable def fedGradSmooth (g : V → V) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x y, ‖g y-g x‖ ≤ L*‖y-x‖

noncomputable def fedLowerHessian (g : V → V) (σ : ℝ) : Prop :=
  ∀ x, ∃ D : V →L[ℝ] V, HasFDerivAt g D x ∧
    ∀ v, -σ*‖v‖^2 ≤ ⟪v,D v⟫_ℝ

noncomputable def fedMonotonicity (g : V → V) (σ : ℝ) : Prop :=
  ∀ x y, σ*‖y-x‖^2 ≤ ⟪y-x,g y-g x⟫_ℝ

noncomputable def fedTaylorUpper (F : V → ℝ) (g : V → V) (L : ℝ) : Prop :=
  ∀ x y, F y ≤ F x + ⟪g x,y-x⟫_ℝ + (L/2)*‖y-x‖^2

lemma fedLineDerivative (x d : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x+s • d) d t := by
  simpa using ((hasDerivAt_id' t).smul_const d).const_add x

lemma fedHessianImpliesMonotonicity {g : V → V} {σ : ℝ}
    (h : fedLowerHessian g σ) : fedMonotonicity g (-σ) := by
  intro x y
  let d := y-x
  let f := fun t : ℝ => ⟪d,g (x+t • d)⟫_ℝ + (σ*‖d‖^2)*t
  have hd (t : ℝ) : ∃ b : ℝ, HasDerivAt f b t ∧ 0 ≤ b := by
    obtain ⟨D,hD,hcurv⟩ := h (x+t • d)
    have ht := hD.comp_hasDerivAt t (fedLineDerivative x d t)
    have hi := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t ht
    refine ⟨⟪d,D d⟫_ℝ + σ*‖d‖^2, ?_, by linarith [hcurv d]⟩
    convert hi.add ((hasDerivAt_id' t).const_mul (σ*‖d‖^2)) using 1
    · funext z
      rfl
    · simp
  have hder : Differentiable ℝ f := fun t => (hd t).choose_spec.1.differentiableAt
  have hm := monotone_of_deriv_nonneg hder (fun t => by
    obtain ⟨b,bh,bp⟩ := hd t
    rwa [bh.deriv])
  have hz := hm (show (0:ℝ) ≤ 1 by norm_num)
  have eq : x+d = y := by simp [d]
  simp only [f, zero_smul, add_zero, mul_zero, one_smul, eq, mul_one] at hz
  rw [inner_sub_right]
  linarith

lemma fedTaylorFromSmooth {F : V → ℝ} {g : V → V} {L : ℝ}
    (hF : fedGradient F g) (hs : fedGradSmooth g L) : fedTaylorUpper F g L := by
  intro x y
  let d := y-x
  let f := fun t : ℝ => F (x+t • d) - t*⟪g x,d⟫_ℝ - (L/2*‖d‖^2)*t^2
  have hd (t : ℝ) : HasDerivAt f
      (⟪g (x+t • d),d⟫_ℝ - ⟪g x,d⟫_ℝ - (L/2*‖d‖^2)*(2*t)) t := by
    have hg := (hF (x+t • d)).comp_hasDerivAt t (fedLineDerivative x d t)
    have hl := (hasDerivAt_id' t).mul_const ⟪g x,d⟫_ℝ
    have hq := ((hasDerivAt_id' t).pow 2).const_mul (L/2*‖d‖^2)
    convert (hg.sub hl).sub hq using 1
    · funext z
      simp [f,Pi.sub_apply,Function.comp_apply] <;> ring
    · simp <;> ring
  have step (t : ℝ) (ht : t ∈ interior (Set.Icc (0:ℝ) 1)) : deriv f t ≤ 0 := by
    have ht' : 0 ≤ t := (interior_subset ht).1
    have hnorm := hs.2 x (x+t • d)
    have eq : x+t • d - x = t • d := by abel
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht'] at hnorm
    have hcs := (real_inner_le_norm (g (x+t • d)-g x) d).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg d))
    rw [inner_sub_left] at hcs
    rw [(hd t).deriv]
    nlinarith
  have hc : ContinuousOn f (Set.Icc (0:ℝ) 1) :=
    ((show Differentiable ℝ f from fun t => (hd t).differentiableAt).continuous).continuousOn
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hc
    ((show Differentiable ℝ f from fun t => (hd t).differentiableAt).differentiableOn) step
  have hz := ha (Set.left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
    (Set.right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) (by norm_num : (0:ℝ) ≤ 1)
  have he : x+d = y := by simp [d]
  norm_num [f,he] at hz
  linarith

lemma fedProxMonotone {g : V → V} {Lm μ : ℝ} (h : fedLowerHessian g Lm) (z : V) :
    fedMonotonicity (fedProxGrad g μ z) (μ-Lm) := by
  intro x y
  have hc := fedHessianImpliesMonotonicity h x y
  have eq : fedProxGrad g μ z y - fedProxGrad g μ z x =
      (g y-g x) + μ • (y-x) := by unfold fedProxGrad; rw [smul_sub,smul_sub,smul_sub]; abel
  rw [eq,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  nlinarith

lemma fedStrongDistance {g : V → V} {s : ℝ} (hs : 0 < s) (h : fedMonotonicity g s) (x y : V) :
    ‖y-x‖ ≤ ‖g y-g x‖ / s := by
  have hcs := (h x y).trans (real_inner_le_norm (y-x) (g y-g x))
  by_cases hn : ‖y-x‖ = 0
  · rw [hn]; positivity
  have hp := lt_of_le_of_ne (norm_nonneg (y-x)) (Ne.symm hn)
  apply (le_div_iff₀ hs).2
  apply (mul_le_mul_iff_left₀ hp).1
  convert hcs using 1 <;> ring

lemma fedLocalDisplacement {g : V → V} {μ Lm γ : ℝ} {z w : V}
    (h : fedLowerHessian g Lm) (hs : 0 < μ-Lm) (hi : fedInexact g μ γ z w) :
    ‖w-z‖ ≤ ((1+γ)/(μ-Lm))*‖g z‖ := by
  have d := fedStrongDistance hs (fedProxMonotone (μ:=μ) h z) z w
  have li := hi.2.2
  rw [fedProxGradBase] at li d
  refine d.trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hs.le
  exact (norm_sub_le _ _).trans (by nlinarith [li])

lemma fedExactDisplacement {g : V → V} {μ Lm γ : ℝ} {z w wStar : V}
    (h : fedLowerHessian g Lm) (hs : 0 < μ-Lm) (hi : fedInexact g μ γ z w)
    (exactRoot : fedProxGrad g μ z wStar = 0) :
      ‖wStar-w‖ ≤ (γ/(μ-Lm))*‖g z‖ ∧ ‖wStar-z‖ ≤ (1/(μ-Lm))*‖g z‖ := by
  have j := fedProxMonotone (μ:=μ) h z
  have hw := fedStrongDistance hs j w wStar
  have hz := fedStrongDistance hs j z wStar
  have li := hi.2.2
  rw [fedProxGradBase] at li
  rw [exactRoot,zero_sub,norm_neg] at hw
  rw [exactRoot,fedProxGradBase,zero_sub,norm_neg] at hz
  constructor
  · refine hw.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right li hs.le
  · simpa [one_div, div_eq_mul_inv, mul_comm] using hz

noncomputable def fedUniform (K : ℕ) (hK : 0 < K) : FedWeights (Fin K) where
  weight := fun _ => (K:ℝ)⁻¹
  nonnegative := fun _ => inv_nonneg.mpr (Nat.cast_nonneg K)
  total := by
    have hz : (K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    simp [nsmul_eq_mul, mul_inv_cancel₀ hz]

structure FedBatch {N : ℕ} (p : FedWeights (Fin N)) (K : ℕ) where
  positive : 0 < K
  samples : FedWeights (Fin K → Fin N)
  distinct : ∀ s, samples.weight s ≠ 0 → Function.Injective s
  marginal : ∀ j i, fedExpect samples (fun s => if s j = i then 1 else 0) = p.weight i

variable {N K : ℕ}

lemma FedBatch.singleMean {p : FedWeights (Fin N)} (q : FedBatch p K)
    (j : Fin K) (x : Fin N → ℝ) :
    fedExpect q.samples (fun s => x (s j)) = fedExpect p x := by
  classical
  unfold fedExpect
  calc
    _ = ∑ s, ∑ i, q.samples.weight s * ((if s j = i then (1:ℝ) else 0) * x i) := by
      apply sum_congr rfl
      intro s _
      rw [← mul_sum]
      congr 1
      simp [ite_mul, sum_ite_eq]
    _ = ∑ i, (∑ s, q.samples.weight s * (if s j = i then 1 else 0))*x i := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun s _ => by ring
    _ = _ := by
      refine sum_congr rfl ?_
      intro i _
      rw [show (∑ s, q.samples.weight s * (if s j = i then (1:ℝ) else 0)) = p.weight i from q.marginal j i]

lemma FedBatch.averageMean {p : FedWeights (Fin N)} (q : FedBatch p K) (x : Fin N → ℝ) :
    fedExpect q.samples (fun s => fedExpect (fedUniform K q.positive) (fun j => x (s j))) =
      fedExpect p x := by
  classical
  simp only [fedExpect, mul_sum]
  rw [sum_comm]
  simp_rw [fun (s : Fin K → Fin N) j => mul_left_comm (q.samples.weight s) ((fedUniform K q.positive).weight j) (x (s j))]
  simp_rw [← mul_sum]
  change fedExpect (fedUniform K q.positive) (fun j => fedExpect q.samples (fun s => x (s j))) = fedExpect p x
  simp_rw [q.singleMean]
  exact fedExpectConst _ _

noncomputable def fedAverage {p : FedWeights (Fin N)} (q : FedBatch p K) (u : Fin N → V) (s : Fin K → Fin N) :=
  fedMean (fedUniform K q.positive) (fun j => u (s j))

lemma fedAverageSub {p : FedWeights (Fin N)} (q : FedBatch p K) (u : Fin N → V) (s : Fin K → Fin N) (w : V) :
    fedAverage q u s - w = fedAverage q (fun i => u i - w) s := by
  unfold fedAverage
  rw [fedMeanSub, fedMeanConst]

lemma fedSampleTaylor {p : FedWeights (Fin N)} (q : FedBatch p K) (F : V → ℝ) (g : V → V)
    {L : ℝ} (hL : 0 ≤ L) (hT : fedTaylorUpper F g L) (w : V) (u : Fin N → V) :
    fedExpect q.samples (fun s => F (fedAverage q u s)) ≤
      F w + fedExpect p (fun i => ⟪g w,u i-w⟫_ℝ) + L/2*fedSquare p (fun i => u i-w) := by
  let p₀ := fedUniform K q.positive
  have bound (s : Fin K → Fin N) :
      F (fedAverage q u s) ≤ F w +
        fedExpect p₀ (fun j => ⟪g w,u (s j)-w⟫_ℝ) +
            L/2*fedExpect p₀ (fun j => ‖u (s j)-w‖^2) := by
    refine (hT w (fedAverage q u s)).trans ?_
    rw [fedAverageSub, show ⟪g w,fedAverage q (fun i => u i-w) s⟫_ℝ =
      fedExpect p₀ (fun j => ⟪g w,u (s j)-w⟫_ℝ) from fedMeanRightInner _ _ _]
    have sq : ‖fedAverage q (fun i => u i-w) s‖^2 ≤ fedExpect p₀ (fun j => ‖u (s j)-w‖^2) :=
      fedSqMean p₀ (fun j => u (s j)-w)
    have hLhalf : 0 ≤ L/2 := by positivity
    exact add_le_add_right (mul_le_mul_of_nonneg_left sq hLhalf) _
  have hb := fedExpectMono q.samples bound
  rw [fedExpectAdd, fedExpectAdd, fedExpectConst, fedExpectScale] at hb
  dsimp only [p₀] at hb
  rw [q.averageMean (fun i => ⟪g w,u i-w⟫_ℝ), q.averageMean (fun i => ‖u i-w‖^2)] at hb
  exact hb

noncomputable def fedRhoBase (L Lm μ γ B : ℝ) : ℝ :=
  (1-γ*B)/μ - L*B*(1+γ)/((μ-Lm)*μ) - L*(1+γ)^2*B^2/(2*(μ-Lm)^2)

noncomputable def fedRho (L Lm μ γ B : ℝ) (K : ℕ) : ℝ :=
  1/μ - γ*B/μ - B*(1+γ)*Real.sqrt 2/((μ-Lm)*Real.sqrt K) -
  L*B*(1+γ)/((μ-Lm)*μ) - L*(1+γ)^2*B^2/(2*(μ-Lm)^2) -
  L*B^2*(1+γ)^2/((μ-Lm)^2*K)*(2*Real.sqrt (2*K)+2)

lemma fedRhoLeBase {L Lm μ γ B : ℝ} {K : ℕ} (hL : 0 ≤ L) (hμ : 0 < μ-Lm)
    (hγ : 0 ≤ γ) (hB : 0 ≤ B) : fedRho L Lm μ γ B K ≤ fedRhoBase L Lm μ γ B := by
  unfold fedRho fedRhoBase
  have tail₁ : 0 ≤ B*(1+γ)*Real.sqrt 2/((μ-Lm)*Real.sqrt K) := by positivity
  have tail₂ : 0 ≤ L*B^2*(1+γ)^2/((μ-Lm)^2*K)*(2*Real.sqrt (2*K)+2) := by positivity
  rw [sub_div]
  linarith

lemma fedExpectedDescent {p : FedWeights (Fin N)} (q : FedBatch p K)
    (F : Fin N → V → ℝ) (g : Fin N → V → V) {L Lm μ γ B : ℝ}
    (hF : ∀ i, fedGradient (F i) (g i)) (hS : ∀ i, fedGradSmooth (g i) L)
    (hH : ∀ i, fedLowerHessian (g i) Lm) (hL : 0 ≤ L) (hLm : 0 ≤ Lm) (hμ : 0 < μ-Lm)
    (hγ : 0 ≤ γ) (hB : 0 ≤ B) (w : V) (u : Fin N → V)
    (hi : ∀ i, fedInexact (g i) μ γ w (u i)) (hb : fedBLocal p (fun i => g i w) B) :
    fedExpect q.samples (fun s => fedGlobal p F (fedAverage q u s)) ≤
      fedGlobal p F w - fedRhoBase L Lm μ γ B * ‖fedMean p (fun i => g i w)‖^2 := by
  let vg := fun i => g i w
  let c := fedMean p vg
  let δ := fun i => u i-w
  let A := (1+γ)/(μ-Lm)
  let e := fun i => fedProxGrad (g i) μ w (u i)
  have hpos : 0 < μ := by linarith
  have hA : 0 ≤ A := by dsimp [A];positivity
  have localSize (i : Fin N) : ‖δ i‖ ≤ A*‖vg i‖ := fedLocalDisplacement (hH i) hμ (hi i)
  have err (i : Fin N) : ‖e i‖ ≤ γ*‖vg i‖ := by simpa [e,vg,fedProxGradBase] using (hi i).2.2
  have dg (i : Fin N) : ‖vg i - g i (u i)‖ ≤ L*‖δ i‖ := by
    simpa [vg,δ,norm_sub_rev] using (hS i).2 (u i) w
  have orientation (i : Fin N) : μ*⟪c,δ i⟫_ℝ ≤
      -⟪c,vg i⟫_ℝ + ‖c‖*(L*A+γ)*‖vg i‖ := by
    have eBound := (real_inner_le_norm c (e i)).trans
      (mul_le_mul_of_nonneg_left (err i) (norm_nonneg c))
    have dBound := (real_inner_le_norm c (vg i - g i (u i))).trans
      (mul_le_mul_of_nonneg_left ((dg i).trans (mul_le_mul_of_nonneg_left (localSize i) hL)) (norm_nonneg c))
    rw [inner_sub_right] at dBound
    have eEq : ⟪c,e i⟫_ℝ = ⟪c,g i (u i)⟫_ℝ + μ*⟪c,δ i⟫_ℝ := by
      simp [e,fedProxGrad,δ,inner_add_right,real_inner_smul_right]
    rw [eEq] at eBound
    nlinarith
  have orientMean := fedExpectMono p orientation
  rw [fedExpectScale, fedExpectAdd, fedExpectScale] at orientMean
  have hneg : fedExpect p (fun i => -⟪c,vg i⟫_ℝ) = -fedExpect p (fun i => ⟪c,vg i⟫_ℝ) := by
    simp [fedExpect, mul_neg, sum_neg_distrib]
  rw [hneg, ← fedMeanRightInner p vg c] at orientMean
  change μ*fedExpect p (fun i => ⟪c,δ i⟫_ℝ) ≤
    -⟪c,c⟫_ℝ + ‖c‖*(L*A+γ)*fedExpect p (fun i => ‖vg i‖) at orientMean
  rw [real_inner_self_eq_norm_sq] at orientMean
  have hvg := fedScaleBound p vg hB hb
  have cNonneg : 0 ≤ ‖c‖*(L*A+γ) := by positivity
  have orientBound : fedExpect p (fun i => ⟪c,δ i⟫_ℝ) ≤
      (-‖c‖^2 + (L*A+γ)*B*‖c‖^2)/μ := by
    apply (le_div_iff₀ hpos).2
    have bound := mul_le_mul_of_nonneg_left hvg cNonneg
    change ‖c‖*(L*A+γ)*fedExpect p (fun i => ‖vg i‖) ≤ ‖c‖*(L*A+γ)*(B*‖c‖) at bound
    nlinarith
  have sqLocal (i : Fin N) : ‖δ i‖^2 ≤ A^2*‖vg i‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (localSize i) _
  have sqTotal := fedExpectMono p sqLocal
  rw [fedExpectScale] at sqTotal
  have sqBound := sqTotal.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg A))
  have globalSmooth : fedGradSmooth (fun z => fedMean p (fun i => g i z)) L := by
    refine ⟨hL,?_⟩
    intro x y
    rw [← fedMeanSub]
    apply (fedMeanNorm p _).trans
    have hz := fedExpectMono p (fun i => (hS i).2 x y)
    rw [fedExpectConst] at hz
    exact hz
  have ht := fedSampleTaylor q (fedGlobal p F) _ hL
    (fedTaylorFromSmooth (fedGlobalDerivative p F g hF) globalSmooth) w u
  change fedExpect q.samples (fun s => fedGlobal p F (fedAverage q u s)) ≤
    fedGlobal p F w + fedExpect p (fun i => ⟪c,δ i⟫_ℝ) + L/2*fedSquare p δ at ht
  refine ht.trans ?_
  have hhalf : 0 ≤ L/2 := by positivity
  refine (add_le_add (add_le_add_right orientBound _) (mul_le_mul_of_nonneg_left sqBound hhalf)).trans ?_
  change fedGlobal p F w + (-‖c‖^2 + (L*A+γ)*B*‖c‖^2)/μ + L/2*(A^2*(‖c‖^2*B^2)) ≤ _
  dsimp [A]
  unfold fedRhoBase
  linarith [show fedGlobal p F w + (-‖c‖^2 + (L*((1+γ)/(μ-Lm))+γ)*B*‖c‖^2)/μ +
      L/2*(((1+γ)/(μ-Lm))^2*(‖c‖^2*B^2)) = fedGlobal p F w -
      ((1-γ*B)/μ-L*B*(1+γ)/((μ-Lm)*μ)-L*(1+γ)^2*B^2/(2*(μ-Lm)^2))*‖c‖^2 by
        field_simp [hpos.ne',hμ.ne'] <;> ring]

lemma fedWeightSumCounts (n : Fin N → ℕ) (positive : 0 < ∑ i, n i) :
    ∑ i, (n i : ℝ)/(∑ j, n j : ℕ) = 1 := by
  rw [← Finset.sum_div]
  have hc : (∑ i, (n i:ℝ)) = (∑ i, n i : ℕ) := by norm_cast
  rw [hc,div_self (Nat.cast_ne_zero.mpr positive.ne')]

noncomputable def fedEmpirical {d n : ℕ} (loss : Fin n → ClientVector d → ℝ) (w : ClientVector d) : ℝ :=
  (∑ j, loss j w)/(n:ℝ)

noncomputable def claim_1 : Prop := ∀ N d (sizes : Fin N → ℕ),
  0 < ∑ i, sizes i → ∃ p : FedWeights (Fin N),
    (∀ i, p.weight i = (sizes i:ℝ)/(∑ j, sizes j : ℕ)) ∧
    (∀ (F : Fin N → ClientVector d → ℝ) w,
      fedGlobal p F w = (∑ i, (sizes i : ℝ)*F i w)/(∑ j, sizes j : ℕ)) ∧
    ∀ (loss : ∀ i : Fin N, Fin (sizes i) → ClientVector d → ℝ) w,
      (∀ i, 0 < sizes i) →
      fedGlobal p (fun i => fedEmpirical (loss i)) w =
        (∑ i, ∑ j, loss i j w)/(∑ j, sizes j : ℕ)

theorem prove_claim_1 : claim_1 := by
  intro N d sizes hp
  let p : FedWeights (Fin N) :=
    ⟨fun i => (sizes i:ℝ)/(∑ j, sizes j : ℕ), fun i => by positivity, fedWeightSumCounts sizes hp⟩
  have globalE (F : Fin N → ClientVector d → ℝ) (w : ClientVector d) :
      fedGlobal p F w = (∑ i, (sizes i : ℝ)*F i w)/(∑ j, sizes j : ℕ) := by
    change (∑ i, ((sizes i:ℝ)/(∑ j, sizes j : ℕ))*F i w) = _
    rw [Finset.sum_div]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨p,fun _ => rfl,globalE,?_⟩
  intro loss w has
  rw [globalE]
  congr 1
  exact sum_congr rfl fun i _ => by
    unfold fedEmpirical
    have h : (sizes i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (has i).ne'
    field_simp

noncomputable def claim_2 : Prop := ∀ d (F : ClientVector d → ℝ) g,
  fedGradient F g → ∀ (μ γ : ℝ) (z x : ClientVector d),
    HasFDerivAt (fedProx F μ z) (innerSL ℝ (fedProxGrad g μ z x)) x ∧
    (fedInexact g μ γ z x ↔ 0 ≤ γ ∧ γ ≤ 1 ∧ ‖g x + μ • (x-z)‖ ≤ γ*‖g z‖)

theorem prove_claim_2 : claim_2 := by
  intro d F g h μ γ z x
  exact ⟨fedProxDerivative F g h μ z x,by simp [fedInexact,fedProxGradBase,fedProxGrad]⟩

/-- Both print procedures group one local result per selected device. -/
noncomputable def fedSubsetInclusion {N K Ω : ℕ} (p : FedWeights (Fin N))
    (q : FedWeights (Fin Ω)) (S : Fin Ω → Finset (Fin N)) : Prop :=
  (∀ s, (S s).card = K) ∧
  ∀ k, fedExpect q (fun s => if k ∈ S s then 1 else 0) = p.weight k

lemma fedSubsetOnlyOne {N K Ω : ℕ} {p : FedWeights (Fin N)}
    {q : FedWeights (Fin Ω)} {S : Fin Ω → Finset (Fin N)}
    (h : fedSubsetInclusion (K:=K) p q S) : K = 1 := by
  have expectCard : fedExpect q (fun s => ((S s).card:ℝ)) = K := by
    rw [show (fun s => ((S s).card:ℝ)) = fun _ => (K:ℝ) from funext (fun s => by rw [h.1 s])]
    exact fedExpectConst _ _
  have sumCard (s : Fin Ω) : (∑ k : Fin N, if k ∈ S s then (1:ℝ) else 0) = (S s).card := by
    simp [← sum_filter]
  have rearrange : (∑ k, fedExpect q (fun s => if k ∈ S s then 1 else 0)) =
      fedExpect q (fun s => ((S s).card:ℝ)) := by
    unfold fedExpect
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [←mul_sum, sumCard]
  simp_rw [h.2] at rearrange
  have eq : (K:ℝ) = 1 := expectCard.symm.trans (rearrange.symm.trans p.total)
  exact_mod_cast eq

noncomputable def fedSubAverage {N K : ℕ} (S : Finset (Fin N)) (u : Fin N → V) : V :=
  (K:ℝ)⁻¹ • ∑ i ∈ S, u i

noncomputable def fedSGD {V : Type*} [AddCommGroup V] [Module ℝ V] (η : ℝ) (b : ℕ → V → V) (E : ℕ) (w : V) : V :=
  Nat.rec w (fun t x => x - η • b t x) E

abbrev FedAlgSelected (N K : ℕ) := { S : Finset (Fin N) // S.card = K }

/-- The selected devices have no repeats. The weight of a uniformly chosen
    member of the selected set is p. This specifies the marginal used by the
    equal-weight update, with the joint law left as a parameter. -/
structure FedAlgSampling {N : ℕ} (p : FedWeights (Fin N)) (K : ℕ) where
  positive : 0 < K
  law : FedWeights (FedAlgSelected N K)
  marginal : ∀ k,
    fedExpect law (fun S => if k ∈ S.val then (K : ℝ)⁻¹ else 0) = p.weight k

lemma FedAlgSampling.averageExpectation {N K : ℕ} {p : FedWeights (Fin N)}
    (q : FedAlgSampling p K) (x : Fin N → ℝ) :
    fedExpect q.law (fun S => (K : ℝ)⁻¹ * ∑ k ∈ S.val, x k) = fedExpect p x := by
  classical
  have hAt (S : FedAlgSelected N K) :
      (K : ℝ)⁻¹ * ∑ k ∈ S.val, x k =
        ∑ k, (if k ∈ S.val then (K : ℝ)⁻¹ else 0) * x k := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ k ∈ S.val, (if k ∈ S.val then (K : ℝ)⁻¹ else 0) * x k := by
        exact sum_congr rfl (fun k hk => by rw [if_pos hk])
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        simp [hk]
  unfold fedExpect
  calc
    _ = ∑ S, ∑ k, q.law.weight S * ((if k ∈ S.val then (K : ℝ)⁻¹ else 0) * x k) := by
      apply sum_congr rfl
      intro S _
      dsimp only
      rw [hAt S, Finset.mul_sum]
    _ = ∑ k, (∑ S, q.law.weight S * (if k ∈ S.val then (K : ℝ)⁻¹ else 0)) * x k := by
      rw [Finset.sum_comm]
      refine sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_mul]
      exact sum_congr rfl (fun S _ => by rw [mul_assoc])
    _ = _ := by
      exact sum_congr rfl (fun k _ => by
        rw [show (∑ S, q.law.weight S * (if k ∈ S.val then (K : ℝ)⁻¹ else 0)) = p.weight k
          from q.marginal k])

noncomputable def fedAlgRun {W : Type*} (T : ℕ) (initial : W) (step : Fin T → W → W) :
    ℕ → W
  | 0 => initial
  | t+1 => if ht : t < T then step ⟨t, ht⟩ (fedAlgRun T initial step t)
           else fedAlgRun T initial step t

lemma fedAlgRunStep {W : Type*} (T : ℕ) (initial : W) (step : Fin T → W → W) (t : Fin T) :
    fedAlgRun T initial step (t.val+1) = step t (fedAlgRun T initial step t.val) := by
  rw [fedAlgRun, dif_pos t.isLt]

/-- A local stochastic gradient is obtained from a minibatch of component
    losses of the empirical objective. Its particular batch sequence is input. -/
structure FedAlgLosses (d : ℕ) (F : ClientVector d → ℝ) where
  count : ℕ
  weight : FedWeights (Fin count)
  loss : Fin count → ClientVector d → ℝ
  gradient : Fin count → ClientVector d → ClientVector d
  objective : F = fedGlobal weight loss
  differentiable : ∀ j, fedGradient (loss j) (gradient j)

abbrev FedAlgMiniBatch (n : ℕ) := { B : Finset (Fin n) // B.Nonempty }

structure FedAlgEpoch (n : ℕ) where
  steps : ℕ
  batch : ℕ → FedAlgMiniBatch n

noncomputable def fedAlgMiniGrad {d : ℕ} {F : ClientVector d → ℝ} (data : FedAlgLosses d F)
    (B : FedAlgMiniBatch data.count) (x : ClientVector d) : ClientVector d :=
  (B.val.card : ℝ)⁻¹ • ∑ j ∈ B.val, data.gradient j x

noncomputable def fedAlgLocalSGD {d : ℕ} {F : ClientVector d → ℝ} (data : FedAlgLosses d F)
    (η μ : ℝ) (center : ClientVector d) (schedule : ℕ → FedAlgEpoch data.count) :
    ℕ → ClientVector d
  | 0 => center
  | e+1 => fedSGD η
      (fun j => fedProxGrad (fedAlgMiniGrad data ((schedule e).batch j)) μ center)
      (schedule e).steps (fedAlgLocalSGD data η μ center schedule e)

noncomputable def fedAlgAvgSGD {d : ℕ} {F : ClientVector d → ℝ} (data : FedAlgLosses d F)
    (η : ℝ) (center : ClientVector d) (schedule : ℕ → FedAlgEpoch data.count) :
    ℕ → ClientVector d
  | 0 => center
  | e+1 => fedSGD η
      (fun j => fedAlgMiniGrad data ((schedule e).batch j))
      (schedule e).steps (fedAlgAvgSGD data η center schedule e)

lemma fedAlgSgdZeroProx {d : ℕ} {F : ClientVector d → ℝ} (data : FedAlgLosses d F)
    (η : ℝ) (center : ClientVector d) (schedule : ℕ → FedAlgEpoch data.count) (E : ℕ) :
    fedAlgLocalSGD data η 0 center schedule E = fedAlgAvgSGD data η center schedule E := by
  induction E with
  | zero => rfl
  | succ e ih =>
    simp only [fedAlgLocalSGD, fedAlgAvgSGD, ih]
    have h : (fun j => fedProxGrad (fedAlgMiniGrad data ((schedule e).batch j)) 0 center) =
      fun j => fedAlgMiniGrad data ((schedule e).batch j) := by
        funext j x
        simp [fedProxGrad]
    rw [h]

noncomputable def claim_3 : Prop :=
  ∀ (N K T d : ℕ) (p : FedWeights (Fin N)) (q : Fin T → FedAlgSampling p K)
    (selected : Fin T → FedAlgSelected N K) (F : Fin N → ClientVector d → ℝ)
    (data : ∀ k, FedAlgLosses d (F k))
    (schedule : ∀ (_ : Fin T) (k : Fin N), ℕ → FedAlgEpoch (data k).count)
    (η : ℝ) (E : ℕ) (w0 : ClientVector d),
    0 < K → K ≤ N → (∀ t, 0 < (q t).law.weight (selected t)) →
    ∃ (w : ℕ → ClientVector d) (localPoint : Fin T → Fin N → ClientVector d),
      w 0 = w0 ∧
      ∀ t : Fin T,
        (∀ k ∈ (selected t).val,
          localPoint t k = fedAlgAvgSGD (data k) η (w t.val) (schedule t k) E) ∧
        w (t.val+1) = fedSubAverage (K:=K) (selected t).val (localPoint t)

theorem prove_claim_3 : claim_3 := by
  intro N K T d p q selected F data schedule η E w0 _ _ _
  let localAt := fun (t : Fin T) (z : ClientVector d) (k : Fin N) =>
    fedAlgAvgSGD (data k) η z (schedule t k) E
  let advance := fun t z => fedSubAverage (K:=K) (selected t).val (localAt t z)
  let w := fedAlgRun T w0 advance
  exact ⟨w, fun t => localAt t (w t.val), rfl,
    fun t => ⟨fun _ _ => rfl, fedAlgRunStep T w0 advance t⟩⟩

noncomputable def fedUniformTwo : FedWeights (Fin 2) := fedUniform 2 (by decide)

noncomputable def claim_4 : Prop := ∀ N d (F : Fin N → ClientVector d → ℝ) (g : Fin N → ClientVector d → ClientVector d),
  (∀ i, fedGradient (F i) (g i)) → ∀ z μ (γ : ℕ → Fin N → ℝ) t i x,
    HasFDerivAt (fedProx (F i) μ z) (innerSL ℝ (fedProxGrad (g i) μ z x)) x ∧
    (fedInexact (g i) μ (γ t i) z x ↔
      0 ≤ γ t i ∧ γ t i ≤ 1 ∧ ‖g i x+μ • (x-z)‖ ≤ γ t i*‖g i z‖)

theorem prove_claim_4 : claim_4 := by
  intro N d F g h z μ γ t i x
  exact prove_claim_2 d (F i) (g i) (h i) μ (γ t i) z x

noncomputable def claim_5 : Prop :=
  ∀ (N K T d : ℕ) (p : FedWeights (Fin N)) (q : Fin T → FedAlgSampling p K)
    (selected : Fin T → FedAlgSelected N K) (F : Fin N → ClientVector d → ℝ)
    (g : Fin N → ClientVector d → ClientVector d) (μ : ℝ)
    (γ : Fin T → Fin N → ℝ) (w0 : ClientVector d)
    (solver : Fin T → ClientVector d → Fin N → ClientVector d),
    0 < K → K ≤ N → (∀ t, 0 < (q t).law.weight (selected t)) →
    (∀ k, fedGradient (F k) (g k)) →
    let w := fedAlgRun T w0
      (fun t z => fedSubAverage (K:=K) (selected t).val (solver t z))
    (∀ t : Fin T, ∀ k ∈ (selected t).val,
        fedInexact (g k) μ (γ t k) (w t.val) (solver t (w t.val) k)) →
    ∃ localPoint : Fin T → Fin N → ClientVector d,
      w 0 = w0 ∧
      ∀ t : Fin T,
        (∀ k ∈ (selected t).val,
          localPoint t k = solver t (w t.val) k ∧
          fedGradient (fedProx (F k) μ (w t.val)) (fedProxGrad (g k) μ (w t.val)) ∧
          fedInexact (g k) μ (γ t k) (w t.val) (localPoint t k)) ∧
        w (t.val+1) = fedSubAverage (K:=K) (selected t).val (localPoint t)

theorem prove_claim_5 : claim_5 := by
  intro N K T d p q selected F g μ γ w0 solver _ _ _ hgrad
  dsimp only
  intro hsolve
  let advance := fun t z => fedSubAverage (K:=K) (selected t).val (solver t z)
  let w := fedAlgRun T w0 advance
  refine ⟨fun t => solver t (w t.val), rfl, fun t => ⟨?_, fedAlgRunStep T w0 advance t⟩⟩
  intro k hk
  exact ⟨rfl, fedProxDerivative (F k) (g k) (hgrad k) μ (w t.val), hsolve t k hk⟩

noncomputable def fedStrongConvex (F : V → ℝ) (μ : ℝ) : Prop := ∀ x y (a b : ℝ),
  0 ≤ a → 0 ≤ b → a+b=1 →
  F (a • x + b • y) ≤ a*F x + b*F y - μ/2*a*b*‖x-y‖^2

noncomputable def claim_6 : Prop := ∀ d (F : ClientVector d → ℝ) g μ Lm z,
  fedGradient F g → fedLowerHessian g Lm → 0 ≤ Lm → Lm ≤ μ →
    ConvexOn ℝ Set.univ (fedProx F μ z) ∧
    (ConvexOn ℝ Set.univ F → fedStrongConvex (fedProx F μ z) μ)

noncomputable def claim_7 : Prop :=
  ∀ (N K T d : ℕ) (p : FedWeights (Fin N)) (q : Fin T → FedAlgSampling p K)
    (selected : Fin T → FedAlgSelected N K) (F : Fin N → ClientVector d → ℝ)
    (g : Fin N → ClientVector d → ClientVector d) (data : ∀ k, FedAlgLosses d (F k))
    (schedule : ∀ (_ : Fin T) (k : Fin N), ℕ → FedAlgEpoch (data k).count)
    (η γ : ℝ) (E : ℕ) (w0 : ClientVector d),
    0 < K → K ≤ N → (∀ t, 0 < (q t).law.weight (selected t)) →
    (∀ k, fedGradient (F k) (g k)) →
    let localSGD := fun t z k => fedAlgAvgSGD (data k) η z (schedule t k) E
    let fedAvg := fedAlgRun T w0 (fun t z => fedSubAverage (K:=K) (selected t).val (localSGD t z))
    (∀ t : Fin T, ∀ k ∈ (selected t).val, fedInexact (g k) 0 γ (fedAvg t.val)
        (localSGD t (fedAvg t.val) k)) →
    ∃ fedProx : ℕ → ClientVector d,
      fedProx 0 = w0 ∧
      (∀ (t : Fin T), ∃ update : Fin N → ClientVector d,
        (∀ k ∈ (selected t).val,
          update k = fedAlgLocalSGD (data k) η 0 (fedProx t.val) (schedule t k) E ∧
          fedInexact (g k) 0 γ (fedProx t.val) (update k)) ∧
        fedProx (t.val+1) = fedSubAverage (K:=K) (selected t).val update) ∧
      ∀ t ≤ T, fedProx t = fedAvg t

theorem prove_claim_7 : claim_7 := by
  intro N K T d p q selected F g data schedule η γ E w0 hK hKN hsupport hgrad
  dsimp only
  intro hinexact
  let localSGD := fun (t : Fin T) (z : ClientVector d) (k : Fin N) =>
    fedAlgAvgSGD (data k) η z (schedule t k) E
  let advance := fun t z => fedSubAverage (K:=K) (selected t).val (localSGD t z)
  let fedAvg := fedAlgRun T w0 advance
  let solver := fun t z k => localSGD t z k
  have hprox := prove_claim_5 N K T d p q selected F g 0 (fun _ _ => γ) w0 solver
    hK hKN hsupport hgrad hinexact
  obtain ⟨u, initial, steps⟩ := hprox
  refine ⟨fedAvg, initial, fun t => ⟨u t, ?_, (steps t).2⟩, fun _ _ => rfl⟩
  intro k hk
  have result := (steps t).1 k hk
  exact ⟨result.1.trans (fedAlgSgdZeroProx (data k) η (fedAvg t.val) (schedule t k) E).symm,
    result.2.2⟩

noncomputable def claim_8 : Prop := ∀ N d (p : FedWeights (Fin N)) (v : Fin N → ClientVector d) B,
  0 ≤ B → (fedBLocal p v B ↔
      0 ≤ B ∧ fedSquare p v ≤ ‖fedMean p v‖^2*B^2)

theorem prove_claim_8 : claim_8 := by
  intro N d p v B hB
  simp [fedBLocal,hB]

noncomputable def claim_9 : Prop :=
  ∀ (N d : ℕ) (p : FedWeights (Fin N)) (F : Fin N → ClientVector d → ℝ)
    (g : Fin N → ClientVector d → ClientVector d) (w : ClientVector d),
    (∀ k, fedGradient (F k) (g k)) →
    let localGrad := fun k => g k w
    let globalGrad := fedMean p localGrad
    (fedSquare p localGrad = ‖globalGrad‖^2 → fedBValue p localGrad = some 1) ∧
    (‖globalGrad‖ ≠ 0 →
      fedBValue p localGrad = some (Real.sqrt (fedSquare p localGrad / ‖globalGrad‖^2)))

theorem prove_claim_9 : claim_9 := by
  intro N d p F g w _
  let localGrad := fun k => g k w
  change
    (fedSquare p localGrad = ‖fedMean p localGrad‖^2 → fedBValue p localGrad = some 1) ∧
    (‖fedMean p localGrad‖ ≠ 0 →
      fedBValue p localGrad = some (Real.sqrt (fedSquare p localGrad / ‖fedMean p localGrad‖^2)))
  refine ⟨fun h => by simp [fedBValue,h], fun h => ?_⟩
  by_cases he : fedSquare p localGrad = ‖fedMean p localGrad‖^2
  · simp [fedBValue, he, div_self (pow_ne_zero 2 h)]
  · simp [fedBValue, he, h]

/-- The wording about stationarity is stronger than the defining equality. -/
lemma fedPrintedEqualityNeedNotBeStationary :
    ∃ (p : FedWeights (Fin 2)) (a : Fin 2 → ℝ),
      fedSquare p a = ‖fedMean p a‖^2 ∧ fedBValue p a = some 1 ∧ fedMean p a ≠ 0 := by
  refine ⟨fedUniformTwo, fun _ => 1, ?_, ?_, ?_⟩
  · simp [fedSquare, fedMeanConst, fedExpectConst]
  · simp [fedBValue, fedSquare, fedMeanConst, fedExpectConst]
  · simp [fedMeanConst]

noncomputable def claim_10 : Prop := ∀ N d (p : FedWeights (Fin N)) (c : ClientVector d),
  fedBValue p (fun _ => c) = some 1

theorem prove_claim_10 : claim_10 := by
  intro N d p c
  simp [fedBValue,fedSquare,fedMeanConst,fedExpectConst]

noncomputable def claim_12 : Prop := ∀ N d (p : FedWeights (Fin N)) (v : Fin N → ClientVector d) b,
  fedBValue p v = some b → 1 ≤ b

theorem prove_claim_12 : claim_12 := by
  intro N d p v b h
  unfold fedBValue at h
  split at h
  · exact (Option.some.inj h) ▸ le_rfl
  · split at h
    · obtain rfl := Option.some.inj h.symm
      have hs : 0 < ‖fedMean p v‖^2 := sq_pos_of_ne_zero (by assumption)
      have q : 1 ≤ fedSquare p v / ‖fedMean p v‖^2 := (le_div_iff₀ hs).2 (by simpa using fedSqMean p v)
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt q
    · contradiction

noncomputable def claim_13 : Prop := ∀ N d (p : FedWeights (Fin N)) (g : Fin N → ClientVector d → ClientVector d) ε,
  0 < ε → (fedBounded p g ε ↔ ∃ Bε, 0 ≤ Bε ∧ ∀ w,
      ε < ‖fedMean p (fun i => g i w)‖^2 → fedBLocal p (fun i => g i w) Bε)


lemma fedBValueAtNonzero (p : FedWeights I) (v : I → V) (h : ‖fedMean p v‖ ≠ 0) :
    fedBValue p v = some (Real.sqrt (fedSquare p v / ‖fedMean p v‖^2)) := by
  unfold fedBValue
  split
  · rename_i he
    rw [he,div_self (pow_ne_zero _ h),Real.sqrt_one]
  · simp [h]

lemma fedBFromActualBound (p : FedWeights I) (v : I → V) (B : ℝ) (hn : ‖fedMean p v‖ ≠ 0)
    (hle : Real.sqrt (fedSquare p v / ‖fedMean p v‖^2) ≤ B) : fedBLocal p v B := by
  have hh : 0 ≤ fedSquare p v / ‖fedMean p v‖^2 := by
    apply div_nonneg (fedExpectNonneg p (fun _ => sq_nonneg _)) (sq_nonneg _)
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt hh] at hs
  have h := (div_le_iff₀ (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)) _)).1 hs
  simpa [fedBLocal,mul_comm] using h

theorem prove_claim_13 : claim_13 := by
  intro N d p g ε hε
  constructor
  · rintro ⟨_,B,h⟩
    refine ⟨max B 0,le_max_right _ _,?_⟩
    intro w hw
    let v := fun i => g i w
    have hn : ‖fedMean p v‖ ≠ 0 := by intro hz; rw [hz] at hw; nlinarith
    obtain ⟨b,e,q⟩ := h w hw
    rw [fedBValueAtNonzero p v hn] at e
    exact fedBFromActualBound p v _ hn ((Option.some.inj e).trans_le (q.trans (le_max_left _ _)))
  · rintro ⟨B,hB,h⟩
    refine ⟨hε,B,?_⟩
    intro w hw
    let v := fun i => g i w
    have hn : ‖fedMean p v‖ ≠ 0 := by intro hz; rw [hz] at hw; nlinarith
    exact ⟨_,fedBValueAtNonzero p v hn,fedDissimilarWitness p v hB (h w hw) hn⟩

noncomputable def fedRoundHyp {N K d : ℕ} (p : FedWeights (Fin N)) (q : FedBatch p K)
    (F : Fin N → ClientVector d → ℝ) (g : Fin N → ClientVector d → ClientVector d)
    (L Lm μ γ : ℝ) (w : ClientVector d) (u : Fin N → ClientVector d) : Prop :=
  (∀ i, fedGradient (F i) (g i)) ∧ (∀ i, fedGradSmooth (g i) L) ∧
  (∀ i, fedLowerHessian (g i) Lm) ∧ 0 ≤ L ∧ 0 < Lm ∧ 0 < μ-Lm ∧
  0 ≤ γ ∧ γ ≤ 1 ∧ fedMean p (fun i => g i w) ≠ 0 ∧
  (∀ i, fedInexact (g i) μ γ w (u i))

noncomputable def claim_14 : Prop := ∀ N K d (p : FedWeights (Fin N)) (q : FedBatch p K) F g L Lm μ γ w u B,
  (∃ ε, fedBounded p g ε) → fedRoundHyp (d:=d) p q F g L Lm μ γ w u →
  0 ≤ B → fedBLocal p (fun i => g i w) B → 0 < fedRho L Lm μ γ B K →
    fedExpect q.samples (fun s => fedGlobal p F (fedAverage q u s)) ≤
      fedGlobal p F w - fedRho L Lm μ γ B K*‖fedMean p (fun i => g i w)‖^2

theorem prove_claim_14 : claim_14 := by
  intro N K d p q F g L Lm μ γ w u B _ h hB hLoc _
  obtain ⟨hF,hS,hH,hL,hLm,hμ,hγ,_,_,hi⟩ := h
  refine (fedExpectedDescent q F g hF hS hH hL hLm.le hμ hγ hB w u hi hLoc).trans ?_
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_right (fedRhoLeBase hL hμ hγ hB) (sq_nonneg _)

lemma fedRhoModel (L Lm μ γ B : ℝ) (K : ℕ) :
    fedRho L Lm μ γ B K = SecondFed_rho L μ (μ-Lm) B γ K := by
  unfold fedRho SecondFed_rho SecondFed_fullCoefficient SecondFed_samplingPenalty
  ring

noncomputable def claim_15 : Prop := ∀ L Lm μ γ B (K : ℕ),
  0 ≤ L → 0 < Lm → 0 < μ-Lm → 0 ≤ γ → γ ≤ 1 → 1 ≤ B → 0 < K →
    0 < fedRho L Lm μ γ B K → γ*B < 1 ∧ B/Real.sqrt K < 1

theorem prove_claim_15 : claim_15 := by
  intro L Lm μ γ B K hL hLm hμ hγ _ hB hK hρ
  rw [fedRhoModel] at hρ
  exact SecondFed_remark_five_necessary L μ (μ-Lm) B γ (K:ℝ)
    hL (by linarith) hμ (by linarith) (by linarith) hγ (by exact_mod_cast hK) hρ

noncomputable def fedLeadInSufficiency : Prop := ∀ L Lm μ γ B (K : ℕ),
  0 < L → 0 < Lm → 0 < μ-Lm → 0 ≤ γ → γ ≤ 1 → 1 ≤ B → 0 < K →
    γ*B < 1 → B/Real.sqrt K < 1 → 0 < fedRho L Lm μ γ B K

theorem fedLeadInCounterexample : ¬fedLeadInSufficiency := by
  intro h
  have ht : (1:ℝ) < Real.sqrt 2 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
  have he : (1:ℝ)/Real.sqrt 2 < 1 := (div_lt_one (by positivity)).2 ht
  have bad := h 1 1 2 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num) (by simpa using he)
  rw [fedRhoModel] at bad
  norm_num [SecondFed_rho,SecondFed_fullCoefficient,SecondFed_samplingPenalty,
    Real.sqrt_ne_zero'.2 (by norm_num : (0:ℝ)<2)] at bad
  linarith [Real.sqrt_nonneg 4]

theorem fedIterationBudget : ∀ (objective gradientMoment : ℕ → ℝ) (lower ρ ε : ℝ),
  0 < ρ → 0 < ε → (∀ t, lower ≤ objective t) →
  (∀ t, objective (t+1) ≤ objective t - ρ*gradientMoment t) →
    ∃ T : ℕ, 0 < T ∧ (T:ℝ) ≤ (objective 0-lower)/(ρ*ε) + 1 ∧
      (∑ t ∈ range T, gradientMoment t)/(T:ℝ) ≤ ε := by
  intro objective grad lower ρ ε hρ hε hLower hStep
  let ratio := (objective 0-lower)/(ρ*ε)
  have hr : 0 ≤ ratio := div_nonneg (sub_nonneg.mpr (hLower 0)) (by positivity)
  let T := ⌊ratio⌋₊ + 1
  have hT : 0 < T := Nat.succ_pos _
  have hu : (T:ℝ) ≤ ratio + 1 := by
    simpa [T,Nat.cast_add,add_comm] using (add_le_add_right (Nat.floor_le hr) (1:ℝ))
  have hb : objective 0-lower ≤ (T:ℝ)*(ρ*ε) := by
    apply (div_le_iff₀ (mul_pos hρ hε)).1
    change ratio ≤ (T:ℝ)
    simpa [T] using (Nat.lt_floor_add_one ratio).le
  exact ⟨T,hT,hu,SecondFed_averaged_gradient_certificate objective grad lower ρ ε hρ hLower hStep T hT hb⟩

noncomputable def claim_21 : Prop := ∀ (N d : ℕ) (p : FedWeights (Fin N))
    (F : Fin N → ClientVector d → ℝ) (g : Fin N → ClientVector d → ClientVector d) (ε σ : ℝ),
  (∀ i, fedGradient (F i) (g i)) → 0 < ε → fedBounded p g ε →
  (∀ w, fedVariance p (fun i => g i w) ≤ σ^2) →
    ∃ Bε : ℝ, 0 ≤ Bε ∧ Bε ≤ Real.sqrt (1+σ^2/ε) ∧
      ∀ w, ε < ‖fedMean p (fun i => g i w)‖^2 →
        ∃ b, fedBValue p (fun i => g i w) = some b ∧ b ≤ Bε

theorem prove_claim_21 : claim_21 := by
  intro N d p F g ε σ _ hε _ hVar
  let B := Real.sqrt (1+σ^2/ε)
  refine ⟨B, Real.sqrt_nonneg _, le_rfl, ?_⟩
  intro w hw
  let v := fun i => g i w
  let G := ‖fedMean p v‖^2
  have hg : ε < G := hw
  have nz : ‖fedMean p v‖ ≠ 0 := by
    intro eq
    dsimp [G] at hg
    rw [eq] at hg
    nlinarith
  have hvar : fedVariance p v ≤ σ^2 := hVar w
  rw [fedVarianceIdentity] at hvar
  have relative : fedBLocal p v B := by
    change fedSquare p v ≤ G * (Real.sqrt (1+σ^2/ε))^2
    rw [Real.sq_sqrt (by positivity)]
    have scaled := mul_le_mul_of_nonneg_right hg.le (div_nonneg (sq_nonneg σ) hε.le)
    have cancel : ε*(σ^2/ε) = σ^2 := by field_simp
    rw [cancel] at scaled
    change fedSquare p v-G ≤ σ^2 at hvar
    nlinarith
  exact ⟨_,fedBValueAtNonzero p v nz,fedDissimilarWitness p v (Real.sqrt_nonneg _) relative nz⟩

noncomputable def claim_22 : Prop := ∀ N K d (p : FedWeights (Fin N)) (q : FedBatch p K) F g L Lm μ γ w u ε σ,
    fedRoundHyp (d:=d) p q F g L Lm μ γ w u → 0 < ε →
    ε ≤ ‖fedMean p (fun i => g i w)‖^2 →
    fedVariance p (fun i => g i w) ≤ σ^2 →
    0 < fedRho L Lm μ γ (Real.sqrt (1+σ^2/ε)) K →
    fedExpect q.samples (fun a => fedGlobal p F (fedAverage q u a)) ≤
      fedGlobal p F w - fedRho L Lm μ γ (Real.sqrt (1+σ^2/ε)) K*‖fedMean p (fun i => g i w)‖^2

theorem prove_claim_22 : claim_22 := by
  intro N K d p q F g L Lm μ γ w u ε σ h hε hg hvar _
  obtain ⟨hF,hS,hH,hL,hLm,hμ,hγ,_,_,hi⟩ := h
  let v := fun i => g i w
  let B := Real.sqrt (1+σ^2/ε)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hb : fedBLocal p v B := by
    rw [fedVarianceIdentity] at hvar
    dsimp [fedBLocal,B]
    rw [Real.sq_sqrt (by positivity)]
    have hc := mul_le_mul_of_nonneg_right hg (div_nonneg (sq_nonneg σ) hε.le)
    have eq : ε*(σ^2/ε) = σ^2 := by field_simp
    rw [eq] at hc
    nlinarith
  refine (fedExpectedDescent q F g hF hS hH hL hLm.le hμ hγ hB w u hi hb).trans ?_
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_right (fedRhoLeBase hL hμ hγ hB) (sq_nonneg _)


noncomputable def claim_23 : Prop := FedProxEmpirical_variancePrintedSection53

theorem refute_claim_23 : ¬claim_23 := FedProxEmpirical_refuteVariancePrintedSection53

noncomputable def claim_24 : Prop := ∀ d (g : ClientVector d → ClientVector d) μ γ z x,
  fedInexact g μ γ z x → ∃ e : ClientVector d,
    g x + μ • (x-z) - e = 0 ∧ ‖e‖ ≤ γ*‖g z‖

theorem prove_claim_24 : claim_24 := by
  intro d g μ γ z x h
  exact ⟨fedProxGrad g μ z x,sub_self _,by simpa [fedProxGradBase] using h.2.2⟩

noncomputable def claim_25 : Prop := ∀ N d (p : FedWeights (Fin N)) (g : Fin N → ClientVector d → ClientVector d)
    (w : ClientVector d) (u e : Fin N → ClientVector d) (μ : ℝ),
  μ ≠ 0 → (∀ i, g i (u i) + μ • (u i-w) - e i = 0) →
  fedMean p u-w = (-1/μ) • fedMean p (fun i => g i (u i)) + (1/μ) • fedMean p e

theorem prove_claim_25 : claim_25 := by
  intro N d p g w u e μ hμ h
  have f (i : Fin N) : u i - w = (-1/μ) • g i (u i) + (1/μ) • e i := by
    have hi := sub_eq_zero.mp (h i)
    apply (smul_right_injective (M:=ClientVector d) hμ)
    change μ • (u i-w) = μ • ((-1/μ) • g i (u i) + (1/μ) • e i)
    rw [smul_add,smul_smul,smul_smul]
    have h1 : μ*(-1/μ) = -1 := by field_simp
    have h2 : μ*(1/μ) = 1 := by field_simp
    rw [h1,h2,neg_smul,one_smul,one_smul,←hi]
    abel
  calc
    _ = fedMean p (fun i => u i-w) := by rw [fedMeanSub,fedMeanConst]
    _ = _ := by
      rw [show (fun i => u i-w) = fun i => (-1/μ) • g i (u i) + (1/μ) • e i from funext f]
      unfold fedMean
      rw [smul_sum,smul_sum,←sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
      congr 1 <;> rw [mul_comm]

noncomputable def claim_26 : Prop := ∀ d (g : ClientVector d → ClientVector d) μ Lm γ z w wStar,
  fedLowerHessian g Lm → 0 < μ-Lm → fedInexact g μ γ z w →
  fedProxGrad g μ z wStar = 0 →
    ‖wStar-w‖ ≤ (γ/(μ-Lm))*‖g z‖ ∧ ‖wStar-z‖ ≤ (1/(μ-Lm))*‖g z‖

theorem prove_claim_26 : claim_26 := by
  intro d g μ Lm γ z w wStar h hs hi ex
  exact fedExactDisplacement h hs hi ex

noncomputable def claim_27 : Prop := ∀ d (g : ClientVector d → ClientVector d) μ Lm γ z w,
  fedLowerHessian g Lm → 0 < μ-Lm → fedInexact g μ γ z w →
    ‖w-z‖ ≤ ((1+γ)/(μ-Lm))*‖g z‖

theorem prove_claim_27 : claim_27 := by
  intro d g μ Lm γ z w h hs hi
  exact fedLocalDisplacement h hs hi

noncomputable def claim_28 : Prop := ∀ N d (p : FedWeights (Fin N)) (g u : Fin N → ClientVector d) w m γ B,
  0 < m → 0 ≤ γ → 0 ≤ B → (∀ i, ‖u i-w‖ ≤ ((1+γ)/m)*‖g i‖) → fedBLocal p g B →
  ‖fedMean p u-w‖ ≤ fedExpect p (fun i => ‖u i-w‖) ∧
  fedExpect p (fun i => ‖u i-w‖) ≤ ((1+γ)/m)*fedExpect p (fun i => ‖g i‖) ∧
  ((1+γ)/m)*fedExpect p (fun i => ‖g i‖) ≤ ((1+γ)/m)*Real.sqrt (fedSquare p g) ∧
  ((1+γ)/m)*Real.sqrt (fedSquare p g) ≤ B*(1+γ)/m*‖fedMean p g‖

theorem prove_claim_28 : claim_28 := by
  intro N d p g u w m γ B hm hγ hB hu hb
  have hA : 0 ≤ (1+γ)/m := by positivity
  refine ⟨?_,?_,mul_le_mul_of_nonneg_left (fedExpectedNormSqrt p g) hA,?_⟩
  · calc
      _ = ‖fedMean p (fun i => u i-w)‖ := by rw [fedMeanSub,fedMeanConst]
      _ ≤ _ := fedMeanNorm p _
  · have h := fedExpectMono p hu
    rw [fedExpectScale] at h
    exact h
  · have hh : Real.sqrt (fedSquare p g) ≤ B*‖fedMean p g‖ := by
      apply (Real.sqrt_le_left (by positivity)).2
      simpa only [mul_pow, mul_comm (B^2), fedBLocal] using hb
    convert mul_le_mul_of_nonneg_left hh hA using 1 <;> ring

noncomputable def fedAuditUnit1 : ClientVector 1 :=
  PiLp.single 2 (0 : Fin 1) (1 : ℝ)

lemma fedAuditUnit1_norm : ‖fedAuditUnit1‖ = 1 := by
  norm_num [fedAuditUnit1, PiLp.norm_single]

noncomputable def claim_29 : Prop :=
  ∀ N d (p : FedWeights (Fin N)) (g : Fin N → ClientVector d → ClientVector d)
      (w : ClientVector d) (previous next e : Fin N → ClientVector d)
      (L μ Lm γ B : ℝ),
    0 < Lm → Lm < μ → 0 ≤ γ → γ ≤ 1 → 0 ≤ B →
    (∀ i, fedGradSmooth (g i) L) →
    (∀ i, g i (next i) + μ • (next i - w) - e i = 0) →
    (∀ i, ‖e i‖ ≤ γ * ‖g i w‖) →
    (∀ i, ‖next i - w‖ ≤ ((1 + γ) / (μ - Lm)) * ‖g i w‖) →
    fedBLocal p (fun i => g i w) B →
    let M := fedMean p (fun i => g i (next i) - g i w - e i)
    let G := fedMean p (fun i => g i w)
    let coef := L * (1 + γ) / (μ - Lm) + γ
    let first := fedExpect p (fun i => L * ‖next i - previous i‖ + ‖e i‖)
    let second := coef * fedExpect p (fun i => ‖g i w‖)
    fedMean p next - w = (-1 / μ) • (G + M) ∧
      ‖M‖ ≤ first ∧ first ≤ second ∧ second ≤ coef * B * ‖G‖

theorem refute_claim_29 : ¬ claim_29 := by
  intro h
  let p := fedUniform 1 (by decide)
  let x := fedAuditUnit1
  let g := fun y : ClientVector 1 => y - (2 : ℝ) • x
  have hn : ‖x‖ = 1 := fedAuditUnit1_norm
  have hs : fedGradSmooth g 1 := by
    refine ⟨by norm_num, fun a b => ?_⟩
    rw [show g b - g a = b - a by dsimp [g]; abel, one_mul]
  have he : g x + (1 : ℝ) • (x - 0) - 0 = 0 := by
    dsimp [g]
    module
  have hg : ‖g 0‖ = 2 := by
    simp [g, norm_smul, hn]
  have hf : fedBLocal p (fun _ => g 0) 1 := by
    simp [fedBLocal, fedSquare, fedMeanConst, fedExpectConst]
  have hx := (h 1 1 p (fun _ => g) 0 (fun _ => x) (fun _ => x) (fun _ => 0)
    1 1 (1/2) 0 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => hs) (fun _ => he)
    (fun _ => by simp) (fun _ => by norm_num [hn, hg]) hf).2.1
  have hm : g x - g 0 - 0 = x := by dsimp [g]; abel
  simp [fedMeanConst, fedExpectConst, hm, hn] at hx <;> norm_num at hx

noncomputable def claim_30 : Prop := ∀ N d (p : FedWeights (Fin N))
    (F : Fin N → ClientVector d → ℝ) (g : Fin N → ClientVector d → ClientVector d)
    (L Lm μ γ B : ℝ) w u,
  (∀ i, fedGradient (F i) (g i)) → (∀ i, fedGradSmooth (g i) L) →
  (∀ i, fedLowerHessian (g i) Lm) → 0 ≤ L → 0 ≤ Lm → 0 < μ-Lm → 0 ≤ γ → 0 ≤ B →
  (∀ i, fedInexact (g i) μ γ w (u i)) → fedBLocal p (fun i => g i w) B →
    let c := fedMean p (fun i => g i w)
    let y := fedMean p u
    let e := fun i => fedProxGrad (g i) μ w (u i)
    let M := fedMean p (fun i => g i (u i)-g i w-e i)
    let stepOne := fedGlobal p F w + ⟪c,y-w⟫_ℝ + L/2*‖y-w‖^2
    let stepTwo := fedGlobal p F w - 1/μ*‖c‖^2 - 1/μ*⟪c,M⟫_ℝ +
      L*(1+γ)^2*B^2/(2*(μ-Lm)^2)*‖c‖^2
    fedGlobal p F y ≤ stepOne ∧ stepOne ≤ stepTwo ∧
      stepTwo ≤ fedGlobal p F w - fedRhoBase L Lm μ γ B * ‖c‖^2

noncomputable def claim_31 : Prop := ∀ d (F : ClientVector d → ℝ) g L w x y,
  fedGradient F g → fedGradSmooth g L →
    ∃ L0 : ℝ, 0 ≤ L0 ∧ L0 ≤ ‖g w‖+L*max ‖x-w‖ ‖y-w‖ ∧
      ‖g w‖+L*max ‖x-w‖ ‖y-w‖ ≤ ‖g w‖+L*(‖x-w‖+‖y-w‖) ∧
      F y ≤ F x+L0*‖y-x‖

noncomputable def claim_32 : Prop := ∀ (J : Type) [Fintype J] d (q : FedWeights J) (F : ClientVector d → ℝ)
    (bar w : ClientVector d) (sample : J → ClientVector d) (L G : ℝ) (L0 : J → ℝ),
    0 ≤ L → (∀ a, L0 a ≤ G+L*(‖bar-w‖+‖sample a-w‖)) →
    (∀ a, F (sample a) ≤ F bar + L0 a*‖sample a-bar‖) →
    let Q := fedExpect q (fun a => L0 a*‖sample a-bar‖)
    fedExpect q (fun a => F (sample a)) ≤ F bar + Q ∧
    Q ≤ (G+2*L*‖bar-w‖)*fedExpect q (fun a => ‖sample a-bar‖) + L*fedExpect q (fun a => ‖sample a-bar‖^2)

theorem prove_claim_32 : claim_32 := by
  intro J _ d q F bar w sample L G L0 hL hb hl
  dsimp
  constructor
  · have h := fedExpectMono q hl
    rwa [fedExpectAdd,fedExpectConst] at h
  · have h (a : J) : L0 a*‖sample a-bar‖ ≤
        (G+2*L*‖bar-w‖)*‖sample a-bar‖ + L*‖sample a-bar‖^2 := by
      have ht : ‖sample a-w‖ ≤ ‖sample a-bar‖+‖bar-w‖ := by
        convert norm_add_le (sample a-bar) (bar-w) using 2 <;> abel
      have hm : L0 a ≤ G+2*L*‖bar-w‖+L*‖sample a-bar‖ := by
        nlinarith [hb a,mul_le_mul_of_nonneg_left ht hL]
      have hs := mul_le_mul_of_nonneg_right hm (norm_nonneg (sample a-bar))
      nlinarith
    have h' := fedExpectMono q h
    rwa [fedExpectAdd,fedExpectScale,fedExpectScale] at h'

noncomputable def claim_33 : Prop := ∀ (J : Type) [Fintype J] d (q : FedWeights J) (v : J → ClientVector d),
  fedExpect q (fun a => ‖v a‖) ≤ Real.sqrt (fedSquare q v)

theorem prove_claim_33 : claim_33 := by
  intro J _ d q v
  exact fedExpectedNormSqrt q v

/-- The scenarios carry an arbitrary joint law of actual device sets. The
    marginal is the probability of a device when averaging within a drawn set. -/
structure FedAuditSubsetLaw {N : ℕ} (p : FedWeights (Fin N)) (K M : ℕ) where
  positive : 0 < K
  law : FedWeights (Fin M)
  selected : Fin M → Finset (Fin N)
  card : ∀ a, (selected a).card = K
  marginal : ∀ i, fedExpect law
    (fun a => if i ∈ selected a then (1 : ℝ) / K else 0) = p.weight i

noncomputable def claim_34 : Prop :=
  ∀ N K M d (p : FedWeights (Fin N)) (q : FedAuditSubsetLaw p K M)
      (v grad : Fin N → ClientVector d) (w : ClientVector d) (μ Lm γ B : ℝ),
    0 < Lm → Lm < μ → 0 ≤ γ → γ ≤ 1 → 0 ≤ B →
    (∀ i, ‖v i - w‖ ≤ ((1 + γ) / (μ - Lm)) * ‖grad i‖) →
    fedBLocal p grad B →
    let c := fedMean p v
    let Z := fun a => fedSubAverage (K := K) (q.selected a) v
    let boundOne := (1 / (K : ℝ)) * fedExpect p (fun i => ‖v i - c‖^2)
    let boundTwo := (2 / (K : ℝ)) * fedExpect p (fun i => ‖v i - w‖^2)
    let boundThree := (2 / (K : ℝ)) * ((1 + γ)^2 / (μ - Lm)^2) *
      fedExpect p (fun i => ‖grad i‖^2)
    fedExpect q.law (fun a => ‖Z a - c‖^2) ≤ boundOne ∧
      boundOne ≤ boundTwo ∧ boundTwo ≤ boundThree ∧
      boundThree ≤ (2 * B^2 / (K : ℝ)) * ((1 + γ)^2 / (μ - Lm)^2) *
        ‖fedMean p grad‖^2

noncomputable def fedAuditPairSet (a : Fin 2) : Finset (Fin 4) :=
  if a = 0 then {0, 1} else {2, 3}

noncomputable def fedAuditPairLaw : FedAuditSubsetLaw (fedUniform 4 (by decide)) 2 2 where
  positive := by decide
  law := fedUniform 2 (by decide)
  selected := fedAuditPairSet
  card := by intro a; fin_cases a <;> decide
  marginal := by
    intro i
    fin_cases i <;> norm_num [fedExpect, fedUniform, fedAuditPairSet, Fin.sum_univ_two] <;>
      decide

theorem refute_claim_34 : ¬ claim_34 := by
  intro h
  let p := fedUniform 4 (by decide)
  let q := fedAuditPairLaw
  let x := fedAuditUnit1
  let v := fun i : Fin 4 => if i = 0 ∨ i = 1 then x else -x
  let g := fun _ : Fin 4 => x
  have hnorm : ‖x‖ = 1 := fedAuditUnit1_norm
  have hvn (i : Fin 4) : ‖v i‖ = 1 := by
    unfold v
    split <;> simp [hnorm]
  have hc : fedMean p v = 0 := by
    simp [fedMean, p, v, fedUniform, Fin.sum_univ_succ]
  have hs (a : Fin 2) : ‖fedSubAverage (K := 2) (q.selected a) v‖^2 = 1 := by
    fin_cases a
    · have hi : fedSubAverage (K := 2) (q.selected 0) v = x := by
        simp [q, fedSubAverage, fedAuditPairLaw, fedAuditPairSet, v]
        module
      simp [hi, hnorm]
    · have hi : fedSubAverage (K := 2) (q.selected 1) v = -x := by
        simp [q, fedSubAverage, fedAuditPairLaw, fedAuditPairSet, v]
        module
      simp [hi, hnorm]
  have hb : fedBLocal p g 1 := by
    simp [fedBLocal, fedSquare, g, fedMeanConst, fedExpectConst]
  have hx := (h 4 2 2 1 p q v g 0 2 1 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i => by norm_num [hvn, g, hnorm]) hb).1
  dsimp only at hx
  rw [hc] at hx
  simp [hs, hvn, fedExpectConst] at hx <;> norm_num at hx

noncomputable def claim_35 : Prop := ∀ L μbar B γ K G Q displacement first second : ℝ,
  0 ≤ L → 0 < μbar → 0 ≤ B → 0 ≤ γ → 0 < K → 0 ≤ G →
  displacement ≤ B*(1+γ)/μbar*G → 0 ≤ first → first ≤ Real.sqrt second →
  second ≤ 2*(B*(1+γ)/μbar*G)^2/K →
  Q ≤ (G+2*L*displacement)*first+L*second →
  Q ≤ (B*(1+γ)*Real.sqrt 2/(μbar*Real.sqrt K)+
    L*B^2*(1+γ)^2/(μbar^2*K)*(2*Real.sqrt (2*K)+2))*G^2

theorem prove_claim_35 : claim_35 := by
  intro L μbar B γ K G Q displacement first second hL hm hB hγ hK hG hd hf h1 h2 hq
  have h := SecondFed_probability_penalty_display L μbar B γ K G Q displacement first second
    hL hm hB hγ hK hG hd hf h1 h2 hq
  simpa [SecondFed_samplingPenalty] using h

noncomputable def claim_36 : Prop := ∀ N d (p : FedWeights (Fin N)) (v : Fin N → ClientVector d),
  fedVariance p v = fedSquare p v - ‖fedMean p v‖^2

theorem prove_claim_36 : claim_36 := by
  intro N d p v
  exact fedVarianceIdentity p v


/-- The displayed standard deviations remain entries of the table. The rounding
    check concerns the mean only. -/
noncomputable def claim_51 : Prop :=
    FedProxEmpirical_tableOne =
      [⟨1000,69035,69,106⟩,⟨200,18345,92,159⟩,
       ⟨143,517106,3616,6808⟩,⟨772,40783,53,32⟩] ∧
    ∀ row ∈ FedProxEmpirical_tableOne, FedProxEmpirical_shownMeanCompatible row

theorem prove_claim_51 : claim_51 :=
  ⟨rfl,FedProxEmpirical_tableOneMeans⟩

noncomputable def claim_54 : Prop := ∀ iidLoss nonIidLoss : ℕ → ℝ,
  ∃ iid nonIid : ℕ → ℝ, iid 0 = 1 ∧ nonIid 0 = 0 ∧
    FedProxEmpirical_followsMuRules iidLoss iid ∧
    FedProxEmpirical_followsMuRules nonIidLoss nonIid

theorem prove_claim_54 : claim_54 := by
  intro iidLoss nonIidLoss
  exact ⟨FedProxEmpirical_muSchedule iidLoss 1,FedProxEmpirical_muSchedule nonIidLoss 0,
    rfl,rfl, FedProxEmpirical_followsPrintedMuRules iidLoss 1,
    FedProxEmpirical_followsPrintedMuRules nonIidLoss 0⟩

noncomputable def fedReportedAccuracy (loss : ℕ → ℝ) (cutoff t : ℕ) : Prop :=
  t ≤ cutoff ∧ FedProxEmpirical_lossStopEvent loss cutoff t ∧
    ∀ j < t, ¬ FedProxEmpirical_lossStopEvent loss cutoff j

noncomputable def claim_58 : Prop :=
  ∀ (lossAvg lossProx accuracyAvg accuracyProx : ℕ → ℝ)
    (roundLimit : ℕ),
    ∃ (roundAvg roundProx : ℕ) (gain : ℝ),
      fedReportedAccuracy lossAvg roundLimit roundAvg ∧
      fedReportedAccuracy lossProx roundLimit roundProx ∧
      gain = accuracyProx roundProx - accuracyAvg roundAvg ∧
      (∀ j, fedReportedAccuracy lossAvg roundLimit j → j = roundAvg) ∧
      (∀ j, fedReportedAccuracy lossProx roundLimit j → j = roundProx)

theorem prove_claim_58 : claim_58 := by
  intro lossAvg lossProx accuracyAvg accuracyProx roundLimit
  obtain ⟨a, hA⟩ := FedProxEmpirical_earliestLossStop lossAvg roundLimit
  obtain ⟨b, hB⟩ := FedProxEmpirical_earliestLossStop lossProx roundLimit
  have uniqueness (loss : ℕ → ℝ) {t j : ℕ}
      (ht : fedReportedAccuracy loss roundLimit t) (hj : fedReportedAccuracy loss roundLimit j) :
      j = t := by
    rcases lt_trichotomy j t with h | h | h
    · exact False.elim (ht.2.2 j h hj.2.1)
    · exact h
    · exact False.elim (hj.2.2 t h ht.2.1)
  exact ⟨a, b, accuracyProx b - accuracyAvg a, hA, hB, rfl,
    fun _ hj => uniqueness lossAvg hA hj, fun _ hj => uniqueness lossProx hB hj⟩

noncomputable def claim_62 : Prop := ∀ (iidLoss : ℕ → ℝ) (variedLoss : Fin 3 → ℕ → ℝ),
  ∃ (iid : ℕ → ℝ) (varied : Fin 3 → ℕ → ℝ),
    iid 0 = 1 ∧ (∀ k, varied k 0 = 0) ∧
    FedProxEmpirical_followsMuRules iidLoss iid ∧
    ∀ k, FedProxEmpirical_followsMuRules (variedLoss k) (varied k)

theorem prove_claim_62 : claim_62 := FedProxEmpirical_printedMuInitialisations

noncomputable def fedSyntheticSpec : ℕ × ℕ × ℕ × List (ℚ × ℚ) :=
  (30,60,10,FedProxEmpirical_syntheticNonIidPairs)

structure FedNormalParameters where
  mean : ℝ
  variance : ℝ

noncomputable def fedIidSpec : (Fin 30 → FedNormalParameters) × (Fin 60 → ℝ) :=
  (fun _ => ⟨0,1⟩, fun _ => 0)

noncomputable def claim_64 : Prop :=
  fedSyntheticSpec = (30,60,10,[(0,0),(1/2,1/2),(1,1)]) ∧
  (∀ k : Fin 30, (fedIidSpec.1 k).mean = 0 ∧ (fedIidSpec.1 k).variance = 1) ∧
  (∀ i : Fin 60, fedIidSpec.2 i = 0) ∧
  (∀ i : Fin 60, FedProxEmpirical_iidCovariance i i = Real.rpow (i.val+1 : ℝ) (-(6/5 : ℝ))) ∧
  (∀ i j : Fin 60, i ≠ j → FedProxEmpirical_iidCovariance i j = 0)

theorem prove_claim_64 : claim_64 := by
  exact ⟨rfl,fun _ => ⟨rfl,rfl⟩,fun _ => rfl,fun _ => if_pos rfl,FedProxEmpirical_iidCovarianceIsPositiveDiagonal.2⟩

noncomputable def fedExperimentSettings : FedProxEmpirical_ExperimentSettings :=
  FedProxEmpirical_implementationSettings

inductive FedLocalSolver
  | sgd

inductive FedDeviceSampling
  | uniform

inductive FedServerWeight
  | localSampleCount

inductive FedCPU
  | intelXeonE52650v4

inductive FedGPU
  | nVidia1080Ti

structure FedImplementationProtocol where
  solver : FedLocalSolver
  sample : FedDeviceSampling
  aggregate : FedServerWeight
  rateDecay : Bool
  servers : ℕ
  cpuModel : FedCPU
  gpuModel : FedGPU

noncomputable def fedImplementationProtocol : FedImplementationProtocol :=
  ⟨.sgd,.uniform,.localSampleCount,false,1,.intelXeonE52650v4,.nVidia1080Ti⟩

noncomputable def claim_65 : Prop :=
  fedExperimentSettings = ⟨10,10,4/5,1/5,[1/100,3/100,3/1000,4/5,3/10],(1,10,1),2,8⟩ ∧
  fedImplementationProtocol =
    ⟨.sgd,.uniform,.localSampleCount,false,1,.intelXeonE52650v4,.nVidia1080Ti⟩ ∧
  fedExperimentSettings.trainFraction + fedExperimentSettings.testFraction = 1 ∧
  ∀ η ∈ fedExperimentSettings.learningRates, 0 < η

theorem prove_claim_65 : claim_65 :=
  ⟨rfl,rfl,FedProxEmpirical_implementationSettingsConsistency⟩

noncomputable def fedSamplingComparisonEpochs (_scheme : Bool) : ℕ := 20

noncomputable def claim_66 : Prop := ∀ scheme, fedSamplingComparisonEpochs scheme = 20

theorem prove_claim_66 : claim_66 := by intro _; rfl


/-- Finite laws of the iterates, with the exact conditional law of the
    server update. The tower equation fixes the meaning of the printed expectations. -/
structure FedTrajectory {N K d : ℕ} (p : FedWeights (Fin N)) (w0 : ClientVector d) where
  outcomes : ℕ → ℕ
  stateLaw : ∀ t, FedWeights (Fin (outcomes t))
  state : ∀ t, Fin (outcomes t) → ClientVector d
  localPoint : ∀ t, Fin (outcomes t) → Fin N → ClientVector d
  draws : ∀ t, Fin (outcomes t) → FedBatch p K
  initial : ∀ j, state 0 j = w0
  tower : ∀ t (test : ClientVector d → ℝ),
    fedExpect (stateLaw (t+1)) (fun j => test (state (t+1) j)) =
      fedExpect (stateLaw t) (fun a => fedExpect (draws t a).samples
        (fun s => test (fedAverage (draws t a) (localPoint t a) s)))

noncomputable def fedExactTrajectory {N K d : ℕ} {p : FedWeights (Fin N)} {w0 : ClientVector d}
    (run : FedTrajectory (K:=K) p w0) (g : Fin N → ClientVector d → ClientVector d) (μ : ℝ) : Prop :=
  ∀ t a k, fedInexact (g k) μ 0 (run.state t a) (run.localPoint t a k)

noncomputable def fedTrajectoryMoment {N K d : ℕ} {p : FedWeights (Fin N)} {w0 : ClientVector d}
    (run : FedTrajectory (K:=K) p w0) (g : Fin N → ClientVector d → ClientVector d) (t : ℕ) : ℝ :=
  fedExpect (run.stateLaw t) (fun a => ‖fedMean p (fun k => g k (run.state t a))‖^2)

noncomputable def fedConvexSetting {N d : ℕ} (F : Fin N → ClientVector d → ℝ)
    (g : Fin N → ClientVector d → ClientVector d) (L : ℝ) : Prop :=
  ∀ k, fedGradient (F k) (g k) ∧ fedGradSmooth (g k) L ∧
    ConvexOn ℝ Set.univ (F k) ∧ fedLowerHessian (g k) 0

noncomputable def claim_19 : Prop := ∀ (N K d : ℕ) (p : FedWeights (Fin N))
    (F : Fin N → ClientVector d → ℝ) (g : Fin N → ClientVector d → ClientVector d)
    (w0 : ClientVector d) (L σ fStar : ℝ),
  0 < L → fedConvexSetting F g L →
  IsGLB (Set.range (fedGlobal p F)) fStar →
  (∀ w, fedVariance p (fun i => g i w) ≤ σ^2) →
  ∃ C ε0 : ℝ, 0 < C ∧ 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
    ∃ μ : ℝ, 0 < μ ∧ 3*L ≤ μ ∧ 4*L*σ^2 ≤ μ*ε ∧
      ∀ run : FedTrajectory (K:=K) p w0, fedExactTrajectory run g μ →
      ∃ T : ℕ, 0 < T ∧
        let Δ := fedGlobal p F w0-fStar
        (T:ℝ) ≤ 1+C*(L*Δ/ε+L*Δ*σ^2/ε^2) ∧
        (∑ t ∈ range T, fedTrajectoryMoment run g t)/(T:ℝ) ≤ ε

/-- The expected objective uses the same law as the gradient moment of wᵗ. -/
noncomputable def fedTrajectoryObjective {N K d : ℕ} {p : FedWeights (Fin N)} {w0 : ClientVector d}
    (run : FedTrajectory (K:=K) p w0) (F : Fin N → ClientVector d → ℝ) (t : ℕ) : ℝ :=
  fedExpect (run.stateLaw t) (fun a => fedGlobal p F (run.state t a))

lemma fedTrajectoryObjectiveZero {N K d : ℕ} {p : FedWeights (Fin N)} {w0 : ClientVector d}
    (run : FedTrajectory (K:=K) p w0) (F : Fin N → ClientVector d → ℝ) :
    fedTrajectoryObjective run F 0 = fedGlobal p F w0 := by
  unfold fedTrajectoryObjective
  simp_rw [run.initial]
  exact fedExpectConst _ _

lemma fedTrajectoryObjectiveLower {N K d : ℕ} {p : FedWeights (Fin N)} {w0 : ClientVector d}
    (run : FedTrajectory (K:=K) p w0) (F : Fin N → ClientVector d → ℝ)
    {fStar : ℝ} (hStar : IsGLB (Set.range (fedGlobal p F)) fStar) (t : ℕ) :
    fStar ≤ fedTrajectoryObjective run F t := by
  have bound := fedExpectMono (run.stateLaw t)
    (fun a => hStar.1 (Set.mem_range_self (run.state t a)))
  rwa [fedExpectConst] at bound

lemma fedExpectMonoOnSupport (p : FedWeights I) {x y : I → ℝ}
    (leOnSupport : ∀ i, 0 < p.weight i → x i ≤ y i) : fedExpect p x ≤ fedExpect p y := by
  unfold fedExpect
  apply sum_le_sum
  intro i _
  rcases eq_or_lt_of_le (p.nonnegative i) with hZero | hPos
  · simp [← hZero]
  · exact mul_le_mul_of_nonneg_left (leOnSupport i hPos) hPos.le

lemma fedTrajectoryDrift {N K d : ℕ} {p : FedWeights (Fin N)} {w0 : ClientVector d}
    (run : FedTrajectory (K:=K) p w0) (F : Fin N → ClientVector d → ℝ)
    (g : Fin N → ClientVector d → ClientVector d) (ρ : ℝ)
    (hStep : ∀ t a, 0 < (run.stateLaw t).weight a →
      fedExpect (run.draws t a).samples
        (fun s => fedGlobal p F (fedAverage (run.draws t a) (run.localPoint t a) s)) ≤
      fedGlobal p F (run.state t a) - ρ * ‖fedMean p (fun i => g i (run.state t a))‖^2)
    (t : ℕ) : fedTrajectoryObjective run F (t+1) ≤
      fedTrajectoryObjective run F t - ρ * fedTrajectoryMoment run g t := by
  unfold fedTrajectoryObjective fedTrajectoryMoment
  rw [run.tower t (fedGlobal p F)]
  have h := fedExpectMonoOnSupport (run.stateLaw t) (hStep t)
  rwa [fedExpectSub, fedExpectScale] at h

/-- Theorem 6 uses the six-term coefficient of Theorem 4 and its hypotheses
    at every reachable round of the actual FedProx run. -/
noncomputable def claim_17 : Prop :=
  ∀ (N K d : ℕ) (p : FedWeights (Fin N))
    (F : Fin N → ClientVector d → ℝ) (g : Fin N → ClientVector d → ClientVector d)
    (w0 : ClientVector d) (ε Bε B L Lm μ γ fStar Δ : ℝ)
    (run : FedTrajectory (K:=K) p w0),
    0 < ε →
    (∀ w, ε < ‖fedMean p (fun k => g k w)‖^2 →
      ∃ b, fedBValue p (fun k => g k w) = some b ∧ b ≤ Bε) →
    Bε ≤ B → 0 ≤ B →
    (∀ t a, 0 < (run.stateLaw t).weight a →
      fedRoundHyp p (run.draws t a) F g L Lm μ γ (run.state t a) (run.localPoint t a) ∧
      fedBLocal p (fun k => g k (run.state t a)) B) →
    IsGLB (Set.range (fedGlobal p F)) fStar → fedGlobal p F w0 - fStar = Δ →
    let ρ := fedRho L Lm μ γ B K
    0 < ρ →
    ∃ T : ℕ, 0 < T ∧
      (T:ℝ) ≤ Δ/(ρ*ε)+1 ∧
      (1 ≤ Δ/(ρ*ε) → (T:ℝ) ≤ 2 * (Δ/(ρ*ε))) ∧
      (∑ t ∈ range T, fedTrajectoryMoment run g t)/(T:ℝ) ≤ ε

theorem prove_claim_17 : claim_17 := by
  dsimp only [claim_17]
  intro N K d p F g w0 ε Bε B L Lm μ γ fStar Δ run hε hBound _ hB hEach hStar hΔ hρ
  let ρ := fedRho L Lm μ γ B K
  have hDis : ∃ ε, fedBounded p g ε := ⟨ε,hε,Bε,hBound⟩
  have hStep (t : ℕ) : fedTrajectoryObjective run F (t+1) ≤
      fedTrajectoryObjective run F t - ρ * fedTrajectoryMoment run g t := by
    apply fedTrajectoryDrift run F g ρ _ t
    intro t a hPos
    obtain ⟨hq,hLoc⟩ := hEach t a hPos
    exact prove_claim_14 N K d p (run.draws t a) F g L Lm μ γ
      (run.state t a) (run.localPoint t a) B hDis hq hB hLoc hρ
  obtain ⟨T,hT,hSize,hAvg⟩ := fedIterationBudget (fedTrajectoryObjective run F)
    (fedTrajectoryMoment run g) fStar ρ ε hρ hε
    (fedTrajectoryObjectiveLower run F hStar) hStep
  rw [fedTrajectoryObjectiveZero, hΔ] at hSize
  exact ⟨T,hT,hSize,fun hRatio => by linarith,hAvg⟩

/-- Appendix A.3's telescoping conclusion, conditional on a uniform positive
    descent coefficient of the displayed order. The choice of μ and the
    approximation signs in the preceding two displays are distinct questions. -/
noncomputable def claim_38 : Prop :=
  ∀ (c : ℝ), 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ (N K d : ℕ) (p : FedWeights (Fin N))
      (F : Fin N → ClientVector d → ℝ) (g : Fin N → ClientVector d → ClientVector d)
      (w0 : ClientVector d) (μ L B fStar Δ : ℝ) (run : FedTrajectory (K:=K) p w0),
    0 < μ → 0 < L → 0 < B → B ≤ Real.sqrt (K:ℝ)/2 →
    fedConvexSetting F g L → fedExactTrajectory run g μ →
    IsGLB (Set.range (fedGlobal p F)) fStar → fedGlobal p F w0 - fStar = Δ →
    (∀ t a, 0 < (run.stateLaw t).weight a →
      fedExpect (run.draws t a).samples
        (fun s => fedGlobal p F (fedAverage (run.draws t a) (run.localPoint t a) s)) ≤
      fedGlobal p F (run.state t a) - (c/(L*B^2)) * ‖fedMean p (fun k => g k (run.state t a))‖^2) →
    ∀ ε : ℝ, 0 < ε →
    ∃ T : ℕ, 0 < T ∧ (T:ℝ) ≤ 1+(C/2)*(L*B^2*Δ/ε) ∧
      (1 ≤ L*B^2*Δ/ε → (T:ℝ) ≤ C*(L*B^2*Δ/ε)) ∧
      ∃ t : ℕ, t < T ∧ fedTrajectoryMoment run g t < ε ∧
        ∃ a : Fin (run.outcomes t),
          0 < (run.stateLaw t).weight a ∧ ‖fedMean p (fun k => g k (run.state t a))‖^2 < ε

theorem prove_claim_38 : claim_38 := by
  intro c hc
  refine ⟨2*(2/c+1), by positivity, ?_⟩
  intro N K d p F g w0 μ L B fStar Δ run _ hL hB _ _ _ hStar hΔ hProgress ε hε
  let H := L*B^2
  have hH : 0 < H := mul_pos hL (sq_pos_of_pos hB)
  let ρ := c/H
  have hρ : 0 < ρ := div_pos hc hH
  obtain ⟨T,hT,hSize,hAvg⟩ := fedIterationBudget (fedTrajectoryObjective run F)
    (fedTrajectoryMoment run g) fStar ρ (ε/2) hρ (by positivity)
    (fedTrajectoryObjectiveLower run F hStar) (fedTrajectoryDrift run F g ρ hProgress)
  have hEq : Δ/(ρ*(ε/2)) = (2/c)*(H*Δ/ε) := by
    dsimp [ρ]
    field_simp [hH.ne',hc.ne',hε.ne'] <;> ring
  rw [fedTrajectoryObjectiveZero,hΔ,hEq] at hSize
  have hRatio : 0 ≤ H*Δ/ε := by
    have hLower : fStar ≤ fedGlobal p F w0 := hStar.1 (Set.mem_range_self w0)
    have hΔ' : 0 ≤ Δ := by linarith
    exact div_nonneg (mul_nonneg hH.le hΔ') hε.le
  refine ⟨T,hT,by change (T:ℝ) ≤ 1+(2*(2/c+1)/2)*(H*Δ/ε); nlinarith, ?_, ?_⟩
  · change 1 ≤ H*Δ/ε → (T:ℝ) ≤ 2*(2/c+1)*(H*Δ/ε)
    intro hLarge
    have hProduct : 0 ≤ (2/c)*(H*Δ/ε) := mul_nonneg (by positivity) hRatio
    nlinarith
  · have hExists : ∃ t, t < T ∧ fedTrajectoryMoment run g t < ε := by
      by_contra! no
      have hSum := sum_le_sum (fun t (ht : t ∈ range T) => no t (mem_range.1 ht))
      have hTR : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
      have hInf : ε ≤ (∑ t ∈ range T, fedTrajectoryMoment run g t)/(T:ℝ) := by
        apply (le_div_iff₀ hTR).2
        simpa [mul_comm] using hSum
      linarith
    obtain ⟨t,ht,hLow⟩ := hExists
    refine ⟨t,ht,hLow,?_⟩
    by_contra! no
    have bound := fedExpectMonoOnSupport (run.stateLaw t)
      (x:=fun _ => ε) (y:=fun a => ‖fedMean p (fun k => g k (run.state t a))‖^2) no
    rw [fedExpectConst] at bound
    exact (not_le.2 hLow) bound

end Audit.A3728
