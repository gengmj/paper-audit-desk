import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3678

open MeasureTheory Filter

/-! Full-setup audit package for arXiv:1910.05575, Theorem 2.2 -/

/-- The empirical quantile of a finite set of calibration values. -/
noncomputable def empQuant (T : Finset ℝ) (β : ℝ) : ℝ :=
  sInf {t : ℝ | β ≤ ((T.filter (fun u => u ≤ t)).card : ℝ) / (T.card : ℝ)}

/-- Calibration values {\hat F(X_i | Y_i) : i = 1, …, n}. -/
noncomputable def calibSet {Ω : Type} (n : ℕ) (Fhat : ℝ → ℝ → ℝ)
    (X Y : Fin (n + 1) → Ω → ℝ) (ω : Ω) : Finset ℝ :=
  (Finset.univ.filter (fun i : Fin (n + 1) => i ≠ Fin.last n)).image
    (fun i => Fhat (X i ω) (Y i ω))

/-- Definition 2.1: the Dist-split prediction band. -/
noncomputable def distBand {Ω : Type} (n : ℕ) (Fhat : ℝ → ℝ → ℝ)
    (X Y : Fin (n + 1) → Ω → ℝ) (α : ℝ) (ω : Ω) (x : ℝ) : Set ℝ :=
  {y : ℝ | empQuant (calibSet n Fhat X Y ω) (α / 2) ≤ Fhat x y ∧
    Fhat x y ≤ empQuant (calibSet n Fhat X Y ω) (1 - α / 2)}

/-- Theorem 2.2 as printed: (X_i, Y_i) are i.i.d. from ν, F and \hat F are continuous
conditional cdfs, and C is the band of Definition 2.1 built from the n calibration values.
Only continuity of F and \hat F is assumed, as in the printed statement. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (α : ℝ), 0 < α → α < 1 →
    ∀ (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] (F Fhat : ℝ → ℝ → ℝ),
      (∀ x, Continuous (F x)) → (∀ x, Continuous (Fhat x)) →
      let P : Measure (Fin (n + 1) → ℝ × ℝ) := Measure.pi (fun _ => ν)
      let X : Fin (n + 1) → (Fin (n + 1) → ℝ × ℝ) → ℝ := fun i ω => (ω i).1
      let Y : Fin (n + 1) → (Fin (n + 1) → ℝ × ℝ) → ℝ := fun i ω => (ω i).2
      1 - α ≤
          (P {ω | Y (Fin.last n) ω ∈ distBand n Fhat X Y α ω (X (Fin.last n) ω)}).toReal ∧
        (P {ω | Y (Fin.last n) ω ∈ distBand n Fhat X Y α ω (X (Fin.last n) ω)}).toReal ≤
          1 - α + 1 / ((n : ℝ) + 1)

/-! ### The counterexample -/

theorem continuous_clamp : Continuous fun y : ℝ => max 0 (min y 1) := by fun_prop

/-- Unit interval measure. -/
noncomputable def unitLeb : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

lemma unitLeb_singleton (x : ℝ) : unitLeb {x} = 0 := by
  rw [unitLeb, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)

lemma unitLeb_prob : IsProbabilityMeasure unitLeb := ⟨by simp [unitLeb]⟩

lemma unitLeb_Ioo : unitLeb (Set.Ioo (0 : ℝ) 1) = 1 := by
  simp [unitLeb]

/-- The joint law of the data: two independent uniform coordinates. -/
noncomputable def jointLeb : Measure (ℝ × ℝ) := unitLeb.prod unitLeb

lemma empQuant_singleton (u : ℝ) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    empQuant {u} β = u := by
  rw [empQuant]
  have hcard : ∀ t : ℝ, (({u} : Finset ℝ).filter (fun v => v ≤ t)).card = if u ≤ t then 1 else 0 := by
    intro t
    split_ifs with ht
    · have hset : ({u} : Finset ℝ).filter (fun v => v ≤ t) = {u} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩
          rfl
        · intro hv
          subst hv
          exact ⟨rfl, ht⟩
      rw [hset]
      simp
    · have hset : ({u} : Finset ℝ).filter (fun v => v ≤ t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv
        rw [Finset.mem_singleton] at hv
        subst hv
        exact ht

      rw [hset]
      simp
  have hset : {t : ℝ | β ≤ (({u} : Finset ℝ).filter (fun v => v ≤ t)).card / (({u} : Finset ℝ).card : ℝ)} =
      Set.Ici u := by
    ext t
    rw [Set.mem_setOf_eq, Set.mem_Ici, hcard t]
    simp only [Finset.card_singleton, Nat.cast_one, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    constructor
    · intro hb
      by_contra hlt
      rw [if_neg hlt] at hb
      norm_num at hb
      linarith
    · intro ht
      rw [if_pos ht]
      simpa using hβ1
  rw [hset, csInf_Ici]

lemma band_one (ω : Fin 2 → ℝ × ℝ) :
    (ω 1).2 ∈ distBand 1 (fun x y => max 0 (min y 1))
        (fun i ω => (ω i).1) (fun i ω => (ω i).2) (3 / 10) ω (ω 1).1 ↔
      max 0 (min (ω 1).2 1) = max 0 (min (ω 0).2 1) := by
  have hfilter : (Finset.univ.filter (fun i : Fin 2 => i ≠ Fin.last 1)) = {0} := by
    ext i
    fin_cases i <;> simp [Fin.last]
  have hT : calibSet 1 (fun x y => max 0 (min y 1)) (fun i ω => (ω i).1) (fun i ω => (ω i).2) ω =
      {max 0 (min (ω 0).2 1)} := by
    rw [calibSet, hfilter]
    simp
  rw [distBand, hT, empQuant_singleton _ _ (by norm_num) (by norm_num),
    empQuant_singleton _ _ (by norm_num) (by norm_num)]
  constructor
  · rintro ⟨hle1, hle2⟩
    exact le_antisymm hle2 hle1
  · intro heq
    exact ⟨heq.ge, heq.le⟩

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  haveI := unitLeb_prob
  haveI : IsProbabilityMeasure jointLeb := by
    constructor
    simp [jointLeb]
  have hmain := h 1 le_rfl (3 / 10) (by norm_num) (by norm_num) jointLeb
    (fun x y => max 0 (min y 1)) (fun x y => max 0 (min y 1))
    (fun x => continuous_clamp) (fun x => continuous_clamp)
  have hmap0 : (Measure.pi (fun _ : Fin 2 => jointLeb)).map (fun ω : Fin 2 → ℝ × ℝ => (ω 0).2) =
      unitLeb := by
    rw [show (fun ω : Fin 2 → ℝ × ℝ => (ω 0).2) = Prod.snd ∘ (fun ω => ω 0) from rfl,
      ← Measure.map_map measurable_snd (by measurability : Measurable fun ω : Fin 2 → ℝ × ℝ => ω 0),
      Measure.pi_map_eval]
    simp [jointLeb]
  have hmap1 : (Measure.pi (fun _ : Fin 2 => jointLeb)).map (fun ω : Fin 2 → ℝ × ℝ => (ω 1).2) =
      unitLeb := by
    rw [show (fun ω : Fin 2 → ℝ × ℝ => (ω 1).2) = Prod.snd ∘ (fun ω => ω 1) from rfl,
      ← Measure.map_map measurable_snd (by measurability : Measurable fun ω : Fin 2 → ℝ × ℝ => ω 1),
      Measure.pi_map_eval]
    simp [jointLeb]
  have hcomp : (Measure.pi (fun _ : Fin 2 => jointLeb))
      {ω : Fin 2 → ℝ × ℝ | (ω 0).2 ∉ Set.Ioo (0 : ℝ) 1} = 0 := by
    rw [show {ω : Fin 2 → ℝ × ℝ | (ω 0).2 ∉ Set.Ioo (0 : ℝ) 1} =
      (fun ω => (ω 0).2) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ from rfl,
      ← Measure.map_apply (by measurability) measurableSet_Ioo.compl, hmap0,
      measure_compl measurableSet_Ioo (by simp [unitLeb_Ioo]), measure_univ, unitLeb_Ioo]
    simp
  have hcomp1 : (Measure.pi (fun _ : Fin 2 => jointLeb))
      {ω : Fin 2 → ℝ × ℝ | (ω 1).2 ∉ Set.Ioo (0 : ℝ) 1} = 0 := by
    rw [show {ω : Fin 2 → ℝ × ℝ | (ω 1).2 ∉ Set.Ioo (0 : ℝ) 1} =
      (fun ω => (ω 1).2) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ from rfl,
      ← Measure.map_apply (by measurability) measurableSet_Ioo.compl, hmap1,
      measure_compl measurableSet_Ioo (by simp [unitLeb_Ioo]), measure_univ, unitLeb_Ioo]
    simp
  have hpairlaw : (Measure.pi (fun _ : Fin 2 => jointLeb)).map
      (fun ω : Fin 2 → ℝ × ℝ => ((ω 0).2, (ω 1).2)) = unitLeb.prod unitLeb := by
    rw [show (fun ω : Fin 2 → ℝ × ℝ => ((ω 0).2, (ω 1).2)) =
      MeasurableEquiv.finTwoArrow ∘ (fun ω i => (ω i).2) from rfl,
      ← Measure.map_map (by measurability) (by measurability),
      Measure.pi_map_pi]
    · rw [show (fun _ : Fin 2 => jointLeb.map Prod.snd) = (fun _ => unitLeb) from by
        funext i
        simp [jointLeb]]
      exact (measurePreserving_finTwoArrow (μ := unitLeb)).map_eq
    · intro i
      exact measurable_snd.aemeasurable
  have hdiag : (Measure.pi (fun _ : Fin 2 => jointLeb))
      {ω : Fin 2 → ℝ × ℝ | (ω 1).2 = (ω 0).2} = 0 := by
    rw [show {ω : Fin 2 → ℝ × ℝ | (ω 1).2 = (ω 0).2} =
      (fun ω => ((ω 0).2, (ω 1).2)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} from by
        ext ω
        simp [eq_comm],
      ← Measure.map_apply (by measurability) (by measurability), hpairlaw]
    rw [Measure.prod_apply (by measurability : MeasurableSet {p : ℝ × ℝ | p.1 = p.2})]
    have hslice : ∀ a : ℝ, unitLeb {b : ℝ | (a, b) ∈ {p : ℝ × ℝ | p.1 = p.2}} = 0 := by
      intro a
      have hset : {b : ℝ | (a, b) ∈ {p : ℝ × ℝ | p.1 = p.2}} = {a} := by
        ext b
        simp
      rw [hset]
      exact unitLeb_singleton a
    simp [unitLeb_singleton]
  have hsub : {ω : Fin 2 → ℝ × ℝ |
      (ω 1).2 ∈ distBand 1 (fun x y => max 0 (min y 1))
        (fun i ω => (ω i).1) (fun i ω => (ω i).2) (3 / 10) ω (ω 1).1} ⊆
      ({ω : Fin 2 → ℝ × ℝ | (ω 0).2 ∉ Set.Ioo (0 : ℝ) 1} ∪
        {ω : Fin 2 → ℝ × ℝ | (ω 1).2 ∉ Set.Ioo (0 : ℝ) 1}) ∪
        {ω : Fin 2 → ℝ × ℝ | (ω 1).2 = (ω 0).2} := by
    intro ω hω
    rw [Set.mem_setOf_eq, band_one] at hω
    by_cases h0 : (ω 0).2 ∈ Set.Ioo (0 : ℝ) 1
    · by_cases h1 : (ω 1).2 ∈ Set.Ioo (0 : ℝ) 1
      · right
        rw [min_eq_left h1.2.le, max_eq_right h1.1.le, min_eq_left h0.2.le,
          max_eq_right h0.1.le] at hω
        exact hω
      · left; right; exact h1
    · left; left; exact h0
  have hnull : (Measure.pi (fun _ : Fin 2 => jointLeb))
      (({ω : Fin 2 → ℝ × ℝ | (ω 0).2 ∉ Set.Ioo (0 : ℝ) 1} ∪
        {ω : Fin 2 → ℝ × ℝ | (ω 1).2 ∉ Set.Ioo (0 : ℝ) 1}) ∪
        {ω : Fin 2 → ℝ × ℝ | (ω 1).2 = (ω 0).2}) = 0 := by
    rw [measure_union_null (measure_union_null hcomp hcomp1) hdiag]
  have hzero : (Measure.pi (fun _ : Fin 2 => jointLeb))
      {ω : Fin 2 → ℝ × ℝ |
        (ω 1).2 ∈ distBand 1 (fun x y => max 0 (min y 1))
          (fun i ω => (ω i).1) (fun i ω => (ω i).2) (3 / 10) ω (ω 1).1} = 0 :=
    le_antisymm (le_trans (measure_mono hsub) (le_of_eq hnull)) bot_le
  have hle : 1 - 3 / 10 ≤ ((Measure.pi (fun _ : Fin 2 => jointLeb))
      {ω : Fin 2 → ℝ × ℝ |
        (ω 1).2 ∈ distBand 1 (fun x y => max 0 (min y 1))
          (fun i ω => (ω i).1) (fun i ω => (ω i).2) (3 / 10) ω (ω 1).1}).toReal :=
    hmain.1
  rw [hzero] at hle
  norm_num at hle

/-! ### Section 3.1: multiclass analogue of Theorem 3.10 (ii) -/

/-- A probability vector on a two-point space. -/
def IsProb2 (p : Fin 2 → ℝ) : Prop := (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1

/-- Profile of a discrete density: mass of the super-level set. -/
noncomputable def profile2 (p : Fin 2 → ℝ) (t : ℝ) : ℝ := ∑ y, if t ≤ p y then p y else 0

/-- Oracle cutoff: largest threshold whose super-level set has coverage at least 1 - alpha. -/
noncomputable def tstar2 (p : Fin 2 → ℝ) (α : ℝ) : ℝ := sSup {t : ℝ | 1 - α ≤ profile2 p t}

/-- Printed profile distance for multiclass classification. -/
def dg2 (p q : Fin 2 → ℝ) : ℝ := ∑ y, (p y - q y) ^ 2

/-- Section 3.1: the classification analogue of Theorem 3.10 (ii):
equal oracle cutoffs force zero printed profile distance. -/
def claim_3 : Prop :=
  ∀ p q : Fin 2 → ℝ, IsProb2 p → IsProb2 q →
    (∀ α : ℝ, 0 < α → α < 1 → tstar2 p α = tstar2 q α) → dg2 p q = 0

/-- Label-swapped probabilities: same profile, different vector. -/
noncomputable def pSwap : Fin 2 → ℝ := ![1 / 5, 4 / 5]

noncomputable def qSwap : Fin 2 → ℝ := ![4 / 5, 1 / 5]

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have hp : IsProb2 pSwap := by
    constructor
    · intro y
      fin_cases y <;> norm_num [pSwap]
    · simp [pSwap, Fin.sum_univ_two]
      norm_num
  have hq : IsProb2 qSwap := by
    constructor
    · intro y
      fin_cases y <;> norm_num [qSwap]
    · simp [qSwap, Fin.sum_univ_two]
      norm_num
  have hts : ∀ α : ℝ, 0 < α → α < 1 → tstar2 pSwap α = tstar2 qSwap α := by
    intro α h0 h1
    have hprof : profile2 pSwap = profile2 qSwap := by
      funext t
      simp only [profile2, pSwap, qSwap, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact add_comm _ _
    rw [tstar2, tstar2, hprof]
  have hd := h pSwap qSwap hp hq hts
  have hdg : dg2 pSwap qSwap = 18 / 25 := by
    simp [dg2, pSwap, qSwap, Fin.sum_univ_two]
    norm_num
  rw [hdg] at hd
  norm_num at hd

/-! ### Theorem 2.5: the limit band is not optimal for the printed loss -/

/-- The interval loss printed in Theorem 2.5 (no factor 1/2 on the width term). -/
noncomputable def lossL (α a b y : ℝ) : ℝ := α * (b - a) + max (a - y) 0 + max (y - b) 0

/-- Expected printed loss when Y is uniform on [0,1]. -/
noncomputable def expLossUnif (α a b : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, lossL α a b y

/-- Theorem 2.5 in the form its proof uses (Lemma 3.15): the band limit
[F^-1(α/2), F^-1(1-α/2)] must be optimal for the printed loss. For F uniform this says
that for every α the interval (α/2, 1-α/2) minimises the expected printed loss. -/
def claim_2 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    IsMinOn (fun p : ℝ × ℝ => expLossUnif α p.1 p.2) {p : ℝ × ℝ | p.1 ≤ p.2} (α / 2, 1 - α / 2)

theorem integral_max_sub (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ y in (0 : ℝ)..1, max (a - y) 0) = a ^ 2 / 2 := by
  have h1 : ∫ y in (0 : ℝ)..a, max (a - y) 0 = ∫ y in (0 : ℝ)..a, (a - y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [max_eq_left]
    rw [Set.uIcc_of_le ha] at hy
    linarith [hy.2]
  have h2 : ∫ y in a..1, max (a - y) 0 = ∫ y in a..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [max_eq_right]
    rw [Set.uIcc_of_le ha1] at hy
    linarith [hy.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (f := fun y => max (a - y) 0)
    ((by fun_prop : Continuous fun y : ℝ => max (a - y) 0).intervalIntegrable 0 a)
    ((by fun_prop : Continuous fun y : ℝ => max (a - y) 0).intervalIntegrable a 1), h1, h2]
  have h3 : ∫ y in (0 : ℝ)..a, (a - y) = a ^ 2 / 2 := by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) a, HasDerivAt (fun y : ℝ => a * y - y ^ 2 / 2) (a - y) y := by
      intro y hy
      have h1 : HasDerivAt (fun y : ℝ => a * y) a y := by
        simpa using (hasDerivAt_id y).const_mul a
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y := by
        simpa using (hasDerivAt_pow 2 y).div_const 2
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    ring
  simp [h3]

theorem integral_max_sub' (b : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    (∫ y in (0 : ℝ)..1, max (y - b) 0) = (1 - b) ^ 2 / 2 := by
  have h1 : ∫ y in (0 : ℝ)..b, max (y - b) 0 = ∫ y in (0 : ℝ)..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [max_eq_right]
    rw [Set.uIcc_of_le hb] at hy
    linarith [hy.2]
  have h2 : ∫ y in b..1, max (y - b) 0 = ∫ y in b..1, (y - b) := by
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [max_eq_left]
    rw [Set.uIcc_of_le hb1] at hy
    linarith [hy.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (f := fun y => max (y - b) 0)
    ((by fun_prop : Continuous fun y : ℝ => max (y - b) 0).intervalIntegrable 0 b)
    ((by fun_prop : Continuous fun y : ℝ => max (y - b) 0).intervalIntegrable b 1), h1, h2]
  have h3 : ∫ y in b..1, (y - b) = (1 - b) ^ 2 / 2 := by
    have hd : ∀ y ∈ Set.uIcc b 1, HasDerivAt (fun y : ℝ => y ^ 2 / 2 - b * y) (y - b) y := by
      intro y hy
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y := by
        simpa using (hasDerivAt_pow 2 y).div_const 2
      have h2 : HasDerivAt (fun y : ℝ => b * y) b y := by
        simpa using (hasDerivAt_id y).const_mul b
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
    ring
  simp [h3]

theorem expLossUnif_eq (α a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    expLossUnif α a b = α * (b - a) + a ^ 2 / 2 + (1 - b) ^ 2 / 2 := by
  have h1 : IntervalIntegrable (fun y : ℝ => max (a - y) 0) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ => max (a - y) 0).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun y : ℝ => max (y - b) 0) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ => max (y - b) 0).intervalIntegrable _ _
  simp only [expLossUnif, lossL]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · rw [integral_max_sub a ha (by linarith), integral_max_sub' b (by linarith) hb,
      intervalIntegral.integral_const]
    ring
  · exact intervalIntegrable_const
  · exact h1
  · exact intervalIntegrable_const.add h1
  · exact h2

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hmin : ∀ x ∈ ({p : ℝ × ℝ | p.1 ≤ p.2} : Set (ℝ × ℝ)),
      expLossUnif (1 / 5) (1 / 5 / 2) (1 - 1 / 5 / 2) ≤ expLossUnif (1 / 5) x.1 x.2 := by
    have h' := h (1 / 5) (by norm_num) (by norm_num)
    simpa only [isMinOn_iff] using h'
  have hle := hmin (1 / 5, 4 / 5) (by norm_num : (1 / 5 : ℝ) ≤ 4 / 5)
  have hA : expLossUnif (1 / 5) (1 / 10) (9 / 10) = 17 / 100 := by
    rw [expLossUnif_eq] <;> norm_num
  have hB : expLossUnif (1 / 5) (1 / 5) (4 / 5) = 4 / 25 := by
    rw [expLossUnif_eq] <;> norm_num
  norm_num at hle
  rw [hA, hB] at hle
  norm_num at hle

end Audit.A3678
