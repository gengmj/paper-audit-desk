import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673

open scoped RealInnerProductSpace
open Finset

noncomputable def scPsi (d : ℕ → ℝ) (μ c η : ℝ) (R : ℕ) : ℝ :=
  let w := fun r : ℕ => ((1 - μ * η)⁻¹) ^ r
  (∑ r ∈ range (R+1), (w r / η * (1-μ*η) * d r - w r / η * d (r+1) + c*η*w r)) /
    (∑ r ∈ range (R+1), w r)

noncomputable def scLogFac (a c : ℝ) : ℝ :=
  if c = 0 then 1 else 1 + Real.log (max 1 (a / c))

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ,
  ∀ (d : ℕ → ℝ), (∀ i, 0 ≤ d i) →
  ∀ (μ m c : ℝ) (R : ℕ), 0 < μ → 0 < m → m ≤ 1 / μ → 0 ≤ c →
    1 / (2 * m * μ) ≤ (R : ℝ) →
    ∃ η : ℝ, 0 < η ∧ η ≤ m ∧ μ * η < 1 ∧
      scPsi d μ c η R ≤ C * scLogFac (μ^2 * R * d 0) c ^ p *
        (μ * d 0 * Real.exp (-(μ*m*R)) + c / (μ*R))

theorem scTel (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (μ c η : ℝ) (R : ℕ)
    (hp : 0 < μ) (he : 0 < η) (hsmall : μ*η < 1)
    (hbig : 1/2 ≤ μ*η*(R+1)) :
    scPsi d μ c η R ≤ 3 * μ * d 0 * Real.exp (1 - μ*η*(R+1)) + c*η := by
  let q := 1 - μ * η
  let w := fun r : ℕ => (q⁻¹)^r
  let W := ∑ r ∈ range (R+1), w r
  have hq : 0 < q := sub_pos.mpr hsmall
  have hw : 0 < W := sum_pos (fun r _ => by unfold w; positivity)
    ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  have geom : μ * η * W * q^R = 1 - q^(R+1) := by
    have h := geom_sum_mul (q⁻¹) (R+1)
    have ha : W * (q⁻¹ - 1) = (q⁻¹) ^ (R+1) - 1 := h
    rw [inv_pow, pow_succ] at ha
    have hmul := congrArg (fun a : ℝ => a * (q^R * q)) ha
    rw [sub_mul, inv_mul_cancel₀ (by positivity : q^R*q ≠ 0), one_mul] at hmul
    rw [pow_succ, ← hmul, show μ * η = 1 - q by unfold q; ring]
    field_simp
  have hex (n : ℕ) : q^n ≤ Real.exp (-(μ*η*(n : ℝ))) := by
    have h : q ≤ Real.exp (-(μ*η)) := by unfold q; linarith only [Real.add_one_le_exp (-(μ*η))]
    convert pow_le_pow_left₀ hq.le h n using 1
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hpow : q^(R+1) ≤ 2/3 := by
    apply (hex (R+1)).trans
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<2/3)]
    push_cast
    linarith only [hbig, Real.add_one_le_exp (μ * η * (R + 1))]
  have bound : d 0 ≤ 3 * μ * d 0 * Real.exp (1 - μ*η*(R+1)) * W * η := by
    have hx := (hex R).trans (Real.exp_le_exp.mpr
      (show -(μ*η*R) ≤ 1 - μ*η*(R+1) by linarith))
    have low : 1 ≤ 3 * (μ * η * W * q^R) := by linarith only [geom, hpow]
    have hd0 := hd 0
    linarith only [mul_le_mul_of_nonneg_left low hd0, mul_le_mul_of_nonneg_left hx
      (by positivity : 0 ≤ μ * η * W * d 0)]
  let b := fun i => w i * q * d i / η
  have step (r : ℕ) :
      w r / η * q * d r - w r / η * d (r+1) + c*η*w r = b r - b (r+1) + c*η*w r := by
    have hs : w (r+1) * q = w r := by
      unfold w
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hq.ne', mul_one]
    unfold b
    rw [hs]
    ring
  change (∑ r ∈ range (R+1), (w r / η * q * d r - w r / η * d (r+1) + c*η*w r)) / W ≤ _
  simp_rw [step]
  rw [sum_add_distrib, sum_range_sub', ← mul_sum]
  apply (div_le_iff₀ hw).mpr
  have last : 0 ≤ b (R+1) := div_nonneg (mul_nonneg
    (by unfold w; positivity) (hd _)) he.le
  have first : b 0 ≤ 3 * μ * d 0 * Real.exp (1 - μ*η*(R+1)) * W := by
    apply (div_le_iff₀ he).mpr
    simp only [w, pow_zero, one_mul]
    exact le_trans (mul_le_of_le_one_left (hd _) (show q ≤ 1 by
      unfold q; exact sub_le_self _ (by positivity))) bound
  change b 0 - b (R+1) + c*η*W ≤ _
  linarith only [first, last]

theorem prove_claim_1 : claim_1 := by
  refine ⟨3 * Real.exp 1 + 1, by positivity, 1, ?_⟩
  intro d hd μ m c R hp hm hcap hc hr
  have hR : 0 < (R : ℝ) := lt_of_lt_of_le (by positivity) hr
  have hd0 := hd 0
  let s := μ * m * R
  let a := μ ^ 2 * R * d 0
  let L := scLogFac a c
  let u := if c = 0 then s else min s L
  have hL : 1 ≤ L := by
    unfold L scLogFac
    split
    · exact le_rfl
    · exact le_add_of_nonneg_right (Real.log_nonneg (le_max_left _ _))
  have hs : 1/2 ≤ s := by
    unfold s
    linarith only [(div_le_iff₀ (by positivity : 0 < 2*m*μ)).mp hr]
  have hu : 1/2 ≤ u := by
    unfold u
    split
    · exact hs
    · exact le_min hs (by linarith)
  have hus : u ≤ s := by unfold u; split; exact le_rfl; exact min_le_left _ _
  have hup : 0 < u := by linarith
  have hLp : 0 < L := by linarith
  let η := u / (μ * (R+1))
  have he : 0 < η := by unfold η; positivity
  have hid : μ * η * (R+1) = u := by unfold η; field_simp
  have he' : η ≤ m := by
    apply (div_le_iff₀ (by positivity : 0 < μ * (R+1))).mpr
    unfold s at hus
    linarith only [hus, mul_pos hp hm]
  have hsmall : μ * η < 1 := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ R+1 by positivity)
    rw [hid]
    unfold s at hus
    linarith only [hus, mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hcap) hR.le]
  refine ⟨η, he, he', hsmall, (scTel d hd μ c η R hp he hsmall (by rwa [hid])).trans ?_⟩
  let A := μ * d 0 * Real.exp (-s)
  let B := c / (μ*R)
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hsum : A+B ≤ L*(A+B) := le_mul_of_one_le_left (add_nonneg ha hb) hL
  have hnoise : c*η ≤ L*B := by
    by_cases hz : c = 0
    · unfold B; simp [hz]
    have hul : u ≤ L := by simp [u, hz]
    have hstep : η ≤ L / (μ*R) := by
      apply (le_div_iff₀ (by positivity : 0 < μ*R)).mpr
      linarith only [hid, hul, mul_pos hp he]
    calc
      c*η ≤ c*(L/(μ*R)) := mul_le_mul_of_nonneg_left hstep hc
      _ = L*B := by unfold B; ring
  have hex : μ * d 0 * Real.exp (-u) ≤ A+B := by
    by_cases eq : u = s
    · rw [eq]; exact le_add_of_nonneg_right hb
    have hz : c ≠ 0 := by intro h; exact eq (by simp [u, h])
    have hc' := lt_of_le_of_ne hc (Ne.symm hz)
    have hmin : u = L := by
      unfold u at eq ⊢
      rw [ite_eq_right hz] at eq ⊢
      exact min_eq_right (le_of_not_ge (fun h => eq (min_eq_left h)))
    apply le_trans _ (le_add_of_nonneg_left ha)
    have hlog : Real.log (max 1 (a/c)) ≤ u := by
      rw [hmin]
      unfold L scLogFac
      rw [ite_eq_right hz]
      linarith
    have hx : a/c ≤ Real.exp u := (le_max_right _ _).trans
      ((Real.exp_log (by positivity : 0 < max 1 (a/c))).symm.le.trans (Real.exp_le_exp.mpr hlog))
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < μ * R)).mpr
    have := (div_le_iff₀ hc').mp hx
    unfold a at this
    linarith only [this]
  rw [hid, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, pow_one]
  change 3 * μ * d 0 * (Real.exp 1 * Real.exp (-u)) + c*η ≤ (3 * Real.exp 1 + 1) * L * (A+B)
  linarith only [mul_le_mul_of_nonneg_left (hex.trans hsum) (by positivity : 0 ≤ 3 * Real.exp 1),
    hnoise, mul_nonneg hLp.le ha]

abbrev ScVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def claim_2 : Prop :=
  ∀ (d : ℕ → ℝ), (∀ r, 0 ≤ d r) →
  ∀ (m c c₁ c₂ : ℝ) (R : ℕ), 0 ≤ m → 0 ≤ c → 0 ≤ c₁ → 0 ≤ c₂ →
    ∃ η : ℝ, 0 < η ∧ η ≤ m ∧
      (1 / ((R : ℝ) + 1)) * (∑ r ∈ range (R + 1),
        (d r / η - d (r + 1) / η + c₁ * η + c₂ * η ^ 2)) ≤
      d 0 / (m * (R + 1)) + 2 * Real.sqrt (c₁ * d 0) / Real.sqrt (R + 1) +
      2 * (d 0 / (R + 1)) ^ ((2 : ℝ) / 3) * c₂ ^ ((1 : ℝ) / 3)

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  obtain ⟨t, ht, _, hbad⟩ := h (fun _ => 0) (fun _ => le_rfl) 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)] at hbad
  nlinarith [sq_nonneg t]

def claim_3 : Prop :=
  ∀ (d τ : ℕ) (v : Fin τ → ScVec d),
    (∀ (i j : Fin τ) (a : ℝ), 0 < a →
      ‖v i + v j‖ ^ 2 ≤ (1 + a) * ‖v i‖ ^ 2 + (1 + 1 / a) * ‖v j‖ ^ 2) ∧
    ‖∑ i, v i‖ ^ 2 ≤ (τ : ℝ) * ∑ i, ‖v i‖ ^ 2

theorem prove_claim_3 : claim_3 := by
  intro d τ v
  constructor
  · intro i j a ha
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v i) (v j)) 2).trans
    field_simp
    nlinarith only [sq_nonneg (a * ‖v i‖ - ‖v j‖)]
  · apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ v) 2).trans
    simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖v i‖))

def scRegular {d : ℕ} (h : ScVec d → ℝ) (g : ScVec d → ScVec d) (β μ : ℝ) : Prop :=
  (∀ x, HasGradientAt h (g x) x) ∧
  (∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖) ∧
  (∀ x y, h x + ⟪g x, y - x⟫ + μ / 2 * ‖x - y‖ ^ 2 ≤ h y)

theorem scUpper {d : ℕ} {h : ScVec d → ℝ} {g : ScVec d → ScVec d} {β μ : ℝ}
    (reg : scRegular h g β μ) (x y : ScVec d) :
    h y ≤ h x + ⟪g x, y - x⟫ + β / 2 * ‖y - x‖ ^ 2 := by
  let v := y - x
  let z := fun t : ℝ => x + t • v
  let F := fun t : ℝ => h (z t) - t * ⟪g x, v⟫ - (β / 2 * ‖v‖ ^ 2) * t ^ 2
  have df (t : ℝ) : HasDerivAt F
      (⟪g (z t), v⟫ - ⟪g x, v⟫ - (β / 2 * ‖v‖ ^ 2) * (2 * t)) t := by
    have dz : HasDerivAt z v t := by
      simpa [z] using (((hasDerivAt_id' t).smul_const v).const_add x)
    have dh := (reg.1 (z t)).hasFDerivAt.comp_hasDerivAt t dz
    simpa [F, Function.comp_def, InnerProductSpace.toDual_apply_apply] using!
      ((dh.sub ((hasDerivAt_id' t).mul_const ⟪g x, v⟫)).sub
        (((hasDerivAt_id' t).pow 2).const_mul (β / 2 * ‖v‖ ^ 2)))
  have anti : AntitoneOn F (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (df t).continuousAt.continuousWithinAt)
      (fun t _ => (df t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have h1 := (real_inner_le_norm (g (z t) - g x) v).trans
      (mul_le_mul_of_nonneg_right (reg.2.1 (z t) x) (norm_nonneg v))
    rw [inner_sub_left, show z t - x = t • v by simp [z], norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht0] at h1
    rw [(df t).deriv]
    linarith only [h1]
  have h1 := anti (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp [F, z, v] at h1
  linarith

def claim_5 : Prop :=
  ∀ (d : ℕ) (h : ScVec d → ℝ) (g : ScVec d → ScVec d) (β μ : ℝ),
    0 < β → 0 ≤ μ → scRegular h g β μ → ∀ x y z : ScVec d,
      h z - h y + μ / 4 * ‖y - z‖ ^ 2 - β * ‖z - x‖ ^ 2 ≤ ⟪g x, z - y⟫

theorem prove_claim_5 : claim_5 := by
  intro d h g β μ hb hm reg x y z
  have hy := reg.2.2 x y
  have hz := reg.2.2 x z
  rw [norm_sub_rev x y] at hy
  rw [norm_sub_rev x z] at hz
  have ht : ‖y - z‖ ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 2 * ‖z - x‖ ^ 2 := by
    have hn := norm_sub_le (y - x) (z - x)
    rw [sub_sub_sub_cancel_right] at hn
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2, sq_nonneg (‖y - x‖ - ‖z - x‖)]
  rw [show z - y = (z - x) - (y - x) by abel, inner_sub_right]
  linarith only [hy, hz, scUpper reg x z, mul_le_mul_of_nonneg_left ht hm]

def claim_6 : Prop :=
  ∀ (d : ℕ) (h : ScVec d → ℝ) (g : ScVec d → ScVec d) (β μ : ℝ),
    0 < β → 0 ≤ μ → scRegular h g β μ → ∀ (x y : ScVec d) (η : ℝ),
    0 ≤ η → η ≤ 1 / β →
    ‖x - η • g x - y + η • g y‖ ^ 2 ≤ (1 - μ * η) * ‖x - y‖ ^ 2

theorem scCoco {d : ℕ} {h : ScVec d → ℝ} {g : ScVec d → ScVec d} {β μ : ℝ}
    (hb : 0 < β) (hm : 0 ≤ μ) (reg : scRegular h g β μ) (x y : ScVec d) :
    ‖g x - g y‖ ^ 2 ≤ 2 * β * (h x - h y - ⟪g y, x - y⟫) := by
  let w := g x - g y
  let z := x - (1 / β) • w
  have hlow := reg.2.2 y z
  have hu := scUpper reg x z
  have hz : z - x = -((1 / β) • w) := by simp [z]
  have hz' : z - y = x - y - (1 / β) • w := by unfold z; abel
  have h0 := mul_nonneg (div_nonneg hm (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg ‖y - z‖)
  rw [hz', inner_sub_right, inner_smul_right] at hlow
  rw [hz, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / β)] at hu
  have hi : ⟪g x, w⟫ - ⟪g y, w⟫ = ‖w‖ ^ 2 := by
    rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq w
  have aux : h y + ⟪g y, x - y⟫ ≤ h x - (1 / β) * ‖w‖ ^ 2 +
      β / 2 * (1 / β * ‖w‖) ^ 2 := by
    linarith only [hu, hlow, h0, congrArg (fun a => 1 / β * a) hi]
  change ‖w‖ ^ 2 ≤ _
  field_simp at aux
  linarith only [aux]

theorem prove_claim_6 : claim_6 := by
  intro d h g β μ hb hm reg x y η hn he
  have h1 := scCoco hb hm reg x y
  have h2 := scCoco hb hm reg y x
  have h3 := reg.2.2 x y
  have h4 := reg.2.2 y x
  rw [norm_sub_rev (g y), ← neg_sub x y, inner_neg_right] at h2
  rw [← neg_sub x y, inner_neg_right] at h3
  rw [norm_sub_rev y x] at h4
  have hc : ‖g x - g y‖ ^ 2 ≤ β * ⟪x - y, g x - g y⟫ := by
    rw [real_inner_comm, inner_sub_left]
    linarith only [h1, h2]
  have hm' : μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, g x - g y⟫ := by
    rw [real_inner_comm, inner_sub_left]
    linarith only [h3, h4]
  have hnn := (mul_nonneg hm (sq_nonneg _)).trans hm'
  rw [show x - η • g x - y + η • g y = x - y - η • (g x - g y) by module,
    norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg η), mul_le_mul_of_nonneg_left hm' hn,
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hb).mp he) (mul_nonneg hn hnn)]

def claim_9 : Prop :=
  ∀ (G μ x₀ : ℝ) (K : ℕ), 0 < G → 0 < μ → 0 < x₀ → 2 ≤ K →
  ∃ c : ℝ, 0 < c ∧ ∀ (η x : ℕ → ℝ), x 0 = x₀ →
    (∀ r : ℕ, 1 ≤ r → 0 < η r ∧ η r ≤ 1 / μ ∧
      x (r - 1) * (1 - 2 * μ * η r) ^ K +
        (η r * G / 2) * ∑ t ∈ range K, (1 - (1 - 2 * μ * η r) ^ t) ≤ x r) →
    ∀ R r : ℕ, 1 ≤ r → r ≤ R → c * min x₀ (G / (μ * R)) ≤ x r

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  obtain ⟨c, hc, H⟩ := h 1 1 1 3 (by norm_num) (by norm_num) (by norm_num) (by decide)
  let x : ℕ → ℝ := fun r => if r = 1 then 0 else 1
  specialize H (fun _ => 1) x (by simp [x])
  have recu : ∀ r : ℕ, 1 ≤ r → 0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 / 1 ∧
      x (r - 1) * (1 - 2 * 1 * 1) ^ 3 +
        ((1 : ℝ) * 1 / 2) * ∑ t ∈ range 3, (1 - (1 - 2 * 1 * 1 : ℝ) ^ t) ≤ x r := by
    intro r hr
    by_cases he : r = 1
    · subst r; norm_num [x, sum_range_succ]
    · have hnn : 0 ≤ x (r - 1) := by unfold x; split <;> norm_num
      norm_num [show x r = 1 by simp [x, he], sum_range_succ]
      linarith
  have bad := H recu 1 1 le_rfl le_rfl
  norm_num [x] at bad
  linarith

open MeasureTheory
open scoped ENNReal

noncomputable def scFair : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

theorem scFairProb : IsProbabilityMeasure scFair := by
  constructor
  simp [scFair, ← one_add_one_eq_two]
  rw [← two_mul, one_add_one_eq_two, ENNReal.mul_inv_cancel (by norm_num) (by simp)]

theorem scFairMean (f : Bool → ℝ) :
    (∫ w, f w ∂scFair) = (f false + f true) / 2 := by
  unfold scFair
  rw [integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp
  ring

abbrev scPast {Ω E : Type} [MeasurableSpace E] {τ : ℕ} (X : Fin τ → Ω → E)
    (i : Fin τ) : MeasurableSpace Ω :=
  ⨆ j : Fin τ, ⨆ (_ : j < i), MeasurableSpace.comap (X j) inferInstance

def scMeanAt {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (P : Measure Ω) (m : MeasurableSpace Ω) (X Y : Ω → E) : Prop :=
  Measurable[m] Y ∧ Integrable Y P ∧
    ∀ A : Set Ω, MeasurableSet[m] A → (∫ ω in A, X ω ∂P) = ∫ ω in A, Y ω ∂P

def claim_4 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (τ : ℕ) (X : Fin τ → Ω → E) (σ : ℝ),
    0 ≤ σ → (∀ i, Measurable (X i) ∧ Integrable (X i) P ∧
                        Integrable (fun w => ‖X i w‖ ^ 2) P) →
    (∀ ξ : Fin τ → E, (∀ i, (∫ w, X i w ∂P) = ξ i ∧
      (∫ w, ‖X i w - ξ i‖ ^ 2 ∂P) ≤ σ ^ 2) →
      (∫ w, ‖∑ i, X i w‖ ^ 2 ∂P) ≤ ‖∑ i, ξ i‖ ^ 2 + (τ : ℝ) ^ 2 * σ ^ 2) ∧
    (∀ ξ : Fin τ → Ω → E, (∀ i, scMeanAt P (scPast X i) (X i) (ξ i) ∧
      Integrable (fun w => ‖X i w - ξ i w‖ ^ 2) P ∧
      (∫ w, ‖X i w - ξ i w‖ ^ 2 ∂P) ≤ σ ^ 2) →
      ∀ᵐ w ∂P, (∫ u, ‖∑ i, X i u‖ ^ 2 ∂P) ≤ 2 * ‖∑ i, ξ i w‖ ^ 2 + 2 * τ * σ ^ 2)

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have : IsProbabilityMeasure scFair := scFairProb
  let coin : Bool → ℝ := fun b => if b then 1 else -1
  let X : Fin 2 → Bool → ℝ := ![coin, fun b => 3 * (coin b + 1)]
  let m : Fin 2 → Bool → ℝ := ![fun _ => 0, fun b => 3 * (coin b + 1)]
  have hX : ∀ i, Measurable (X i) ∧ Integrable (X i) scFair ∧
      Integrable (fun w => ‖X i w‖ ^ 2) scFair :=
    fun _ => ⟨measurable_of_finite _, Integrable.of_finite, Integrable.of_finite⟩
  have hmean : ∀ i, scMeanAt scFair (scPast X i) (X i) (m i) := by
    intro i
    fin_cases i
    · change scMeanAt scFair (scPast X 0) coin (fun _ => 0)
      refine ⟨measurable_const, Integrable.of_finite, ?_⟩
      intro A hA
      have he : scPast X 0 = ⊥ := by simp [scPast]
      rw [he, MeasurableSpace.measurableSet_bot_iff] at hA
      rcases hA with rfl | rfl
      · simp
      · rw [setIntegral_univ, setIntegral_univ, scFairMean, scFairMean]
        norm_num [coin]
    · have hc : Measurable[scPast X 1] coin := by
        apply measurable_iff_comap_le.mpr
        exact le_iSup_of_le (0 : Fin 2) (le_iSup_of_le (show (0 : Fin 2) < 1 by decide) le_rfl)
      exact ⟨measurable_const.mul (hc.add measurable_const), Integrable.of_finite, fun _ _ => rfl⟩
  have he := (h Bool scFair ℝ 2 X 1 zero_le_one hX).2 m (fun i =>
    ⟨hmean i, Integrable.of_finite, by
      rw [scFairMean]; fin_cases i <;> norm_num [X, m, coin, Real.norm_eq_abs]⟩)
  have hpos : scFair {false} ≠ 0 := by
    simp [scFair, Set.indicator]
  have bad := (ae_iff_of_countable.mp he) false hpos
  rw [scFairMean] at bad
  norm_num [Fin.sum_univ_two, X, m, coin, Real.norm_eq_abs] at bad

open ProbabilityTheory

theorem scIndOne {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T] (P : Measure Ω)
    [IsProbabilityMeasure P] (z : Fin 1 × Fin 1 → Ω → T) : iIndepFun z P := by
  rw [iIndepFun_iff]
  intro s f _
  rcases s.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · simp [he]
  · have h : s = {a} := by
      ext b
      rw [Subsingleton.elim b a]
      simp [ha]
    simp [h]

noncomputable def scAvg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (v : Fin N → E) : E := ((N : ℝ)⁻¹) • ∑ i, v i

theorem scAvgOne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin 1 → E) : scAvg v = v 0 := by simp [scAvg]

def scNoise {E Ω T : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Ω] [MeasurableSpace T]
    {N K : ℕ} (P : Measure Ω) (z : Fin N × Fin K → Ω → T)
    (f : Fin N → E → ℝ) (g : Fin N → E → E)
    (L : Fin N → E → T → ℝ) (U : Fin N → E → T → E) (σ : ℝ) : Prop :=
  iIndepFun z P ∧ (∀ j, Measurable (z j)) ∧
  (∀ i k k', P.map (z (i,k)) = P.map (z (i,k'))) ∧
  (∀ i x t, HasGradientAt (fun y => L i y t) (U i x t) x) ∧
  ∀ i k x, Integrable (fun w => L i x (z (i,k) w)) P ∧
    (∫ w, L i x (z (i,k) w) ∂P) = f i x ∧
    Integrable (fun w => U i x (z (i,k) w)) P ∧ (∫ w, U i x (z (i,k) w) ∂P) = g i x ∧
    Integrable (fun w => ‖U i x (z (i,k) w) - g i x‖ ^ 2) P ∧
    (∫ w, ‖U i x (z (i,k) w) - g i x‖ ^ 2 ∂P) ≤ σ ^ 2

def scPath {E Ω T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N K : ℕ}
    (X : Ω → E) (Y : Fin N → ℕ → Ω → E) (z : Fin N × Fin K → Ω → T)
    (U : Fin N → E → T → E) (b : Fin N → Ω → E) (η : ℝ) : Prop :=
  (∀ i w, Y i 0 w = X w) ∧ ∀ i (k : Fin K) w,
    Y i (k.val + 1) w = Y i k.val w - η • (U i (Y i k.val w) (z (i,k) w) + b i w)

def scConv {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    (f : Fin N → E → ℝ) (g : Fin N → E → E) (μ : ℝ) : Prop :=
  ∀ i x y, f i x + ⟪g i x, y - x⟫ + μ / 2 * ‖x - y‖ ^ 2 ≤ f i y

def scSmooth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : ℕ} (f : Fin N → E → ℝ) (g : Fin N → E → E) (β : ℝ) : Prop :=
  (∀ i x, HasGradientAt (f i) (g i x) x) ∧ ∀ i x y, ‖g i x - g i y‖ ≤ β * ‖x - y‖

def scBGD {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    (f : Fin N → E → ℝ) (g : Fin N → E → E) (a : E) (G B β : ℝ) : Prop :=
  (∀ x, scAvg (fun i => ‖g i x‖ ^ 2) ≤ G ^ 2 + B ^ 2 * ‖scAvg (fun i => g i x)‖ ^ 2) ∨
  (∀ x, scAvg (fun i => ‖g i x‖ ^ 2) ≤ G ^ 2 +
    2 * β * B ^ 2 * (scAvg (fun i => f i x) - scAvg (fun i => f i a)))

def claim_8 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Ω T : Type) [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (N K : ℕ), 0 < N → 0 < K →
  ∀ (f : Fin N → E → ℝ) (g : Fin N → E → E) (L : Fin N → E → T → ℝ)
    (U : Fin N → E → T → E) (z : Fin N × Fin K → Ω → T)
    (X : Ω → E) (Y : Fin N → ℕ → Ω → E) (a : E) (G B β μ σ l p : ℝ),
    0 ≤ G → 1 ≤ B → 0 < β → 0 ≤ μ → 0 ≤ σ → 0 < p → 0 < l →
    l ≤ 1 / ((1 + B ^ 2) * 8 * β * K * p) →
    scSmooth f g β → scConv f g μ → scBGD f g a G B β →
    (∀ x, scAvg (fun i => f i a) ≤ scAvg (fun i => f i x)) →
    scNoise P z f g L U σ → Measurable X → IndepFun X (fun w j => z j w) P →
    scPath X Y z U (fun _ _ => 0) l →
    (∀ i (k : Fin K), Measurable (Y i (k.val+1)) ∧
        Integrable (fun w => ‖Y i (k.val+1) w - X w‖ ^ 2) P) →
    Integrable (fun w => scAvg (fun i => f i (X w))) P →
    ∀ (F : {m : MeasurableSpace Ω // m ≤ ‹MeasurableSpace Ω›}) (D : Fin N → Fin K → Ω → ℝ),
    Measurable[F.val] X → (∀ i (k : Fin K), Measurable[F.val] (Y i (k.val+1)) ∧
      scMeanAt P F.val (fun w => ‖Y i (k.val+1) w - X w‖ ^ 2) (D i k)) →
    let t := (K : ℝ) * p * l
    ∀ᵐ w ∂P, let drift := scAvg (fun k : Fin K => scAvg (fun i => D i k w))
    3 * β * t * drift ≤ (2 * t / 3) * (∫ w, scAvg (fun i => f i (X w)) ∂P) -
      scAvg (fun i => f i a) + t ^ 2 * σ ^ 2 / (2 * K * p ^ 2) + 18 * β * t ^ 3 * G ^ 2

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have : IsProbabilityMeasure scFair := scFairProb
  have mass : scFair.real {false, true} = 1 := by
    rw [show ({false, true} : Set Bool) = Set.univ by ext b; cases b <;> simp]
    exact probReal_univ
  have hn : scNoise (E := ℝ) (N := 1) (K := 1) scFair (fun _ _ => false)
      (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ => 1) (fun _ _ _ => 0) 0 := by
    refine ⟨scIndOne _ _, fun _ => measurable_const, fun _ _ _ => rfl,
      fun _ x _ => hasGradientAt_const x 1, ?_⟩
    intro i k x
    simp [mass]
  have bad := h ℝ Bool Bool scFair 1 1 (by decide) (by decide)
    (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ => false)
    (fun _ => 0) (fun _ _ _ => 0) 0 1 1 1 0 0 (1/32) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨fun _ x => hasGradientAt_const x 1, by intros; simp⟩
    (by intro i x y; simp)
    (Or.inl (by intro x; simp [scAvgOne]))
    (fun _ => le_rfl) hn measurable_const (indepFun_const_left _ _)
    (by simp [scPath]) (fun _ _ => ⟨measurable_const, Integrable.of_finite⟩)
    Integrable.of_finite ⟨inferInstance, le_rfl⟩ (fun _ _ _ => 0) measurable_const
    (fun _ _ => ⟨measurable_const, measurable_const, Integrable.of_finite, by intros; simp⟩)
  have h0 := (ae_iff_of_countable.mp bad) false (by simp [scFair, Set.indicator])
  norm_num [scAvgOne, mass] at h0

def claim_7 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Ω T : Type) [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (N K : ℕ), 0 < N → 0 < K →
  ∀ (f : Fin N → E → ℝ) (g : Fin N → E → E) (L : Fin N → E → T → ℝ)
    (U : Fin N → E → T → E) (z : Fin N × Fin K → Ω → T)
    (X : Ω → E) (Y : Fin N → ℕ → Ω → E) (a : E) (G B β μ σ l p : ℝ),
    0 ≤ G → 1 ≤ B → 0 < β → 0 ≤ μ → 0 ≤ σ → 0 < p → 0 < l →
    l ≤ 1 / ((1 + B ^ 2) * 8 * β * K * p) →
    scSmooth f g β → scConv f g μ → scBGD f g a G B β →
    (∀ x, scAvg (fun i => f i a) ≤ scAvg (fun i => f i x)) →
    scNoise P z f g L U σ → Measurable X → IndepFun X (fun w j => z j w) P →
    scPath X Y z U (fun _ _ => 0) l →
    (∀ i (k : Fin K), Measurable (Y i (k.val+1)) ∧
        Integrable (fun w => ‖Y i (k.val+1) w - X w‖ ^ 2) P) →
    Integrable (fun w => scAvg (fun i => f i (X w))) P →
    ∀ (S : ℕ) (I : Ω → Finset (Fin N)), 0 < S → S ≤ N →
    Measurable I → (∀ w, (I w).card = S) →
    (∀ J : Finset (Fin N), J.card = S → P.real {w | I w = J} = 1 / (N.choose S : ℝ)) →
    IndepFun I (fun w => (X w, fun j => z j w)) P →
    let X' := fun w => X w + (p / S) • (∑ i ∈ I w, (Y i K w - X w))
    Integrable (fun w => ‖X w - a‖ ^ 2) P → Integrable (fun w => ‖X' w - a‖ ^ 2) P →
    ∀ (F : {m : MeasurableSpace Ω // m ≤ ‹MeasurableSpace Ω›}) (D : Fin N → Fin K → Ω → ℝ),
    Measurable[F.val] X → (∀ i (k : Fin K), Measurable[F.val] (Y i (k.val+1)) ∧
      scMeanAt P F.val (fun w => ‖Y i (k.val+1) w - X w‖ ^ 2) (D i k)) →
    let t := (K : ℝ) * p * l
    ∀ᵐ w ∂P, let drift := scAvg (fun k : Fin K => scAvg (fun i => D i k w))
    (∫ v, ‖X' v - a‖ ^ 2 ∂P) ≤
      (1 - μ * t / 2) * (∫ v, ‖X v - a‖ ^ 2 ∂P) + t ^ 2 * σ ^ 2 / (K * S) +
      (1 - (S : ℝ) / N) * (4 * t ^ 2 / S) * G ^ 2 -
      t * ((∫ v, scAvg (fun i => f i (X v)) ∂P) - scAvg (fun i => f i a)) +
      3 * β * t * drift

noncomputable def scGlobal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (g : Fin N → E → E) (x : E) := scAvg (fun i => g i x)

noncomputable def scLoss {E : Type} {N : ℕ} (f : Fin N → E → ℝ) (x : E) :=
  scAvg (fun i => f i x)

def scQuad {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    (g : Fin N → E → E) : Prop :=
  ∀ i x y, g i (x + y) - g i x = g i y - g i 0

def scBHD {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    (g : Fin N → E → E) (δ : ℝ) : Prop :=
  ∀ i x y, ‖(g i y - g i x) - (scGlobal g y - scGlobal g x)‖ ≤ δ * ‖y - x‖ ∧
    -δ * ‖y - x‖ ^ 2 ≤ ⟪g i y - g i x, y - x⟫

def claim_20 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω T : Type) [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (N K : ℕ), 0 < N → 0 < K →
  ∀ (f : Fin N → E → ℝ) (g : Fin N → E → E) (L : Fin N → E → T → ℝ)
    (U : Fin N → E → T → E) (z : Fin N × Fin K → Ω → T)
    (x : E) (Y : Fin N → ℕ → Ω → E) (β σ η : ℝ),
    0 < β → 0 ≤ σ → 0 < η →
    scSmooth f g β → scQuad g → scNoise P z f g L U σ →
    scPath (fun _ => x) Y z U (fun i _ => scGlobal g x - g i x) η →
    ∀ k : ℕ, 1 ≤ k → k ≤ K →
    let X := fun w => scAvg (fun i => Y i k w)
    (∀ i, Integrable (Y i k) P ∧ Integrable (fun w => ‖scGlobal g (Y i k w)‖ ^ 2) P) →
    Integrable (fun w => ‖scGlobal g (X w)‖ ^ 2) P →
    (∫ w, ‖scGlobal g (X w)‖ ^ 2 ∂P) ≤
      scAvg (fun i => ‖scGlobal g (∫ w, Y i k w ∂P)‖ ^ 2) +
      (1 / (N : ℝ) ^ 2) * ∑ i, ∫ w, ‖scGlobal g (Y i k w)‖ ^ 2 ∂P

def scWeak {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) : Prop :=
  ∀ x : E, ConvexOn ℝ Set.univ (fun y => f y + δ / 2 * ‖y - x‖ ^ 2)

theorem scJensen {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {δ c : ℝ} (hd : 0 ≤ δ) (hc : δ / 2 ≤ c) (hf : scWeak f δ)
    {N : ℕ} (hn : 0 < N) (x : E) (b : ℝ) (u : Fin N → E) :
    f (scAvg u) - b ≤ scAvg (fun i => f (u i) - b + c * ‖u i - x‖ ^ 2) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hn
  have hw : (∑ _i : Fin N, (N : ℝ)⁻¹) = 1 := by simp [hp.ne']
  have hj := (hf x).map_sum_le (p := u) (fun _ _ => inv_nonneg.mpr hp.le)
    hw (fun _ _ => Set.mem_univ _)
  rw [← Finset.smul_sum] at hj
  have hj' : f (scAvg u) ≤ ∑ i, (N : ℝ)⁻¹ * (f (u i) + δ / 2 * ‖u i - x‖ ^ 2) := by
    apply le_trans _ hj
    exact le_add_of_nonneg_right (by positivity)
  have hb : (∑ _i : Fin N, (N : ℝ)⁻¹ * b) = b := by rw [← sum_mul, hw, one_mul]
  apply (sub_le_sub hj' (le_refl b)).trans
  unfold scAvg
  rw [smul_eq_mul, mul_sum]
  conv => lhs; rhs; rw [← hb]
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have h0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
    (sq_nonneg ‖u i - x‖)) (inv_nonneg.mpr hp.le)
  linarith only [h0]

def claim_21 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N K k : ℕ), 0 < N → 0 < K → 1 ≤ k → k ≤ K →
  ∀ (f : E → ℝ) (δ : ℝ) (x a : E) (Y : Fin N → Ω → E),
    0 ≤ δ → scWeak f δ →
    (∀ i, Integrable (Y i) P ∧ Integrable (fun w => f (Y i w)) P ∧
        Integrable (fun w => ‖Y i w - x‖ ^ 2) P) →
    let X := fun w => scAvg (fun i => Y i w)
    let c := δ * (1 + 1 / (K : ℝ)) ^ (K - k)
    let ξ := fun i => (∫ w, f (Y i w) ∂P) - f a + c * (∫ w, ‖Y i w - x‖ ^ 2 ∂P)
    let ξm := fun i => f (∫ w, Y i w ∂P) - f a + c * ‖(∫ w, Y i w ∂P) - x‖ ^ 2
    Integrable (fun w => f (X w)) P →
    ((∫ w, f (X w) ∂P) - f a ≤ scAvg ξ) ∧
      f (∫ w, X w ∂P) - f a ≤ scAvg ξm

theorem prove_claim_21 : claim_21 := by
  intro E _ _ _ Ω _ P _ N K k hn hk _ _ f δ x a Y hd hf hi X c ξ ξm hx
  have hc : δ / 2 ≤ c := by
    apply le_trans (show δ / 2 ≤ δ by linarith)
    exact le_mul_of_one_le_right hd (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hbase : (∫ _w : Ω, f a ∂P) = f a := by rw [integral_const, probReal_univ, one_smul]
  constructor
  · let T := fun i w => f (Y i w) - f a + c * ‖Y i w - x‖ ^ 2
    have ht (i) : Integrable (T i) P :=
      ((hi i).2.1.sub (integrable_const _)).add ((hi i).2.2.const_mul c)
    have ht' (i) : (∫ w, T i w ∂P) = ξ i := by
      have hsub : Integrable (fun w => f (Y i w) - f a) P :=
        (hi i).2.1.sub (integrable_const _)
      unfold T
      rw [integral_add hsub ((hi i).2.2.const_mul _),
        integral_sub (hi i).2.1 (integrable_const _), hbase, integral_const_mul]
    have hm : Integrable (fun w => scAvg (fun i => T i w)) P :=
      (integrable_finsetSum univ (fun i _ => ht i)).smul ((N : ℝ)⁻¹)
    have hb : (∫ w, f (X w) - f a ∂P) ≤ ∫ w, scAvg (fun i => T i w) ∂P :=
      integral_mono (hx.sub (integrable_const _)) hm
        (fun w => scJensen hd hc hf hn x (f a) (fun i => Y i w))
    rw [integral_sub hx (integrable_const _), hbase] at hb
    unfold scAvg at hb
    rw [integral_smul, integral_finsetSum _ (fun i _ => ht i)] at hb
    simp_rw [ht'] at hb
    exact hb
  · have hX : (∫ w, X w ∂P) = scAvg (fun i => ∫ w, Y i w ∂P) := by
      unfold X scAvg
      rw [integral_smul, integral_finsetSum _ (fun i _ => (hi i).1)]
    rw [hX]
    exact scJensen hd hc hf hn x (f a) (fun i => ∫ w, Y i w ∂P)

theorem scCenter {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (v : E) (η : ℝ) (e : Ω → E) (hi : Integrable e P) (he : (∫ w, e w ∂P) = 0)
    (hs : Integrable (fun w => ‖e w‖ ^ 2) P) :
    (∫ w, ‖v - η • e w‖ ^ 2 ∂P) = ‖v‖ ^ 2 + η ^ 2 * (∫ w, ‖e w‖ ^ 2 ∂P) := by
  have eq (w : Ω) : ‖v - η • e w‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * η * ⟪v, e w⟫ + η ^ 2 * ‖e w‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [eq]
  have hcross : Integrable (fun w => 2 * η * ⟪v, e w⟫) P :=
    (hi.const_inner v).const_mul _
  have hsub : Integrable (fun w => ‖v‖ ^ 2 - 2 * η * ⟪v, e w⟫) P :=
    (integrable_const _).sub hcross
  rw [integral_add hsub (hs.const_mul (η ^ 2)),
    integral_sub (integrable_const _) hcross, integral_const_mul, integral_const_mul,
    integral_inner hi, he, integral_const, probReal_univ]
  simp

theorem scDriftNum (a b k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ k) :
    (a + a / (21 * k) + b) ^ 2 ≤ (1 + 1 / (2 * k)) * a ^ 2 + 7 * k * b ^ 2 := by
  have hp : 0 < k := by linarith
  have ha2 := mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg a)
  have hab := mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg (mul_nonneg ha hb) hp.le)
  have hb2 := mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (k*b))
  field_simp
  linarith only [ha2, sq_nonneg a, hab, hb2, sq_nonneg (k*b), mul_nonneg hp.le (sq_nonneg (a - 5*k*b))]

def claim_22 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N K : ℕ), 0 < N → 0 < K →
  ∀ (f : Fin N → E → ℝ) (g : Fin N → E → E) (U : Fin N → E → Ω → E)
    (β δ σ η : ℝ), 0 < β → 0 ≤ δ → 0 ≤ σ → 0 < η → 21 * δ * K * η ≤ 1 →
    scSmooth f g β → scQuad g → scBHD g δ →
    (∀ i y, Integrable (U i y) P ∧ (∫ w, U i y w ∂P) = g i y ∧
      Integrable (fun w => ‖U i y w - g i y‖ ^ 2) P ∧
      (∫ w, ‖U i y w - g i y‖ ^ 2 ∂P) ≤ σ ^ 2) →
    ∀ (x y : E) (i : Fin N),
      (∫ w, ‖y - η • (U i y w + scGlobal g x - g i x) - x‖ ^ 2 ∂P) ≤
        (1 + 1 / (2 * K)) * ‖y - x‖ ^ 2 + 7 * K * η ^ 2 * ‖scGlobal g y‖ ^ 2 + η ^ 2 * σ ^ 2

theorem prove_claim_22 : claim_22 := by
  intro E _ _ _ Ω _ P _ N K _ hk f g U β δ σ η _ _ _ hp he _ _ hb hu x y i
  obtain ⟨hi, hm, hs, hv⟩ := hu i y
  let e := fun w => U i y w - g i y
  let D := (g i y - g i x) - (scGlobal g y - scGlobal g x)
  let v := y - x - η • D - η • scGlobal g y
  have hzero : (∫ w, e w ∂P) = 0 := by
    unfold e
    rw [integral_sub hi (integrable_const _), hm, integral_const, probReal_univ, one_smul, sub_self]
  have eq (w : Ω) : y - η • (U i y w + scGlobal g x - g i x) - x =
      v - η • e w := by unfold v D e; module
  simp_rw [eq]
  rw [scCenter v η e (hi.sub (integrable_const _)) hzero hs]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
  have hk' : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < K := by exact_mod_cast hk
  have hsmall : η * ‖D‖ ≤ ‖y - x‖ / (21 * K) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 21 * K)).mpr
    unfold D
    linarith only [mul_le_mul_of_nonneg_left (hb i x y).1
      (by positivity : 0 ≤ 21 * (K : ℝ) * η),
      mul_le_mul_of_nonneg_right he (norm_nonneg (y-x))]
  have hv' : ‖v‖ ≤ ‖y-x‖ + ‖y-x‖ / (21 * K) + η * ‖scGlobal g y‖ := by
    have hd := norm_sub_le (y-x) (η • D)
    have hx := norm_sub_le (y-x-η • D) (η • scGlobal g y)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp] at hd hx
    exact hx.trans (add_le_add_left (hd.trans (add_le_add_right hsmall _)) _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hv' 2).trans
  simpa only [mul_pow, ← mul_assoc] using scDriftNum ‖y-x‖ (η * ‖scGlobal g y‖)
    K (norm_nonneg _) (by positivity) hk'

def claim_23 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω T : Type) [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (N K : ℕ), 0 < N → 0 < K →
  ∀ (f : Fin N → E → ℝ) (g : Fin N → E → E) (L : Fin N → E → T → ℝ)
    (U : Fin N → E → T → E) (z : Fin N × Fin K → Ω → T)
    (x : E) (Y : Fin N → ℕ → Ω → E) (β δ σ η : ℝ),
    0 < β → 0 ≤ δ → 0 ≤ σ → 0 < η →
    (2 * δ * K * η ≤ 1 ∨ β * η ≤ 1) → scBHD g δ →
    scSmooth f g β → scQuad g → scNoise P z f g L U σ →
    scPath (fun _ => x) Y z U (fun i _ => scGlobal g x - g i x) η →
    let X := fun w => scAvg (fun i => Y i K w)
    Integrable X P → Integrable (fun w => scLoss f (X w)) P →
      ((∫ w, scLoss f (X w) ∂P) ≤ scLoss f (∫ w, X w ∂P) + 3 * K * β * (σ ^ 2 / N)) ∧
      (∀ μ : ℝ, 0 < μ → scConv f g μ →
        (∫ w, scLoss f (X w) ∂P) ≤ scLoss f (∫ w, X w ∂P) +
          β * (σ ^ 2 / N) * ∑ k ∈ range K, (1 - μ * η) ^ k)

theorem refute_claim_23 : ¬ claim_23 := by
  intro h
  have : IsProbabilityMeasure scFair := scFairProb
  let c : Bool → ℝ := fun w => if w then 1 else -1
  let f : Fin 1 → ℝ → ℝ := fun _ t => t ^ 2 / 2
  let g : Fin 1 → ℝ → ℝ := fun _ t => t
  let L : Fin 1 → ℝ → Bool → ℝ := fun _ t w => t ^ 2 / 2 + t * c w
  let U : Fin 1 → ℝ → Bool → ℝ := fun _ t w => t + c w
  let z : Fin 1 × Fin 1 → Bool → Bool := fun _ w => w
  let Y : Fin 1 → ℕ → Bool → ℝ := fun _ k w => if k = 0 then 0 else -4 * c w
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    convert ((hasDerivAt_id' x).pow 2).div_const (2 : ℝ) using 1
    norm_num
  have hs : scSmooth f g 1 := by
    refine ⟨fun i x => ?_, by simp [g]⟩
    simpa [f, g] using (hd x).hasGradientAt
  have hn : scNoise scFair z f g L U 1 := by
    refine ⟨scIndOne _ _, fun _ => measurable_id, fun _ _ _ => rfl, ?_, ?_⟩
    · intro i x w
      simpa [L, U] using! ((hd x).add ((hasDerivAt_id' x).mul_const (c w))).hasGradientAt
    · intro i k x
      refine ⟨Integrable.of_finite, ?_, Integrable.of_finite, ?_, Integrable.of_finite, ?_⟩
      all_goals rw [scFairMean]
      all_goals norm_num [z, f, g, U, L, c, Real.norm_eq_abs]
      all_goals ring
  have hh : scBHD g (1/8) := by
    intro i x y
    simp only [scGlobal, scAvgOne, g, sub_self, norm_zero, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    constructor
    · positivity
    · nlinarith [sq_nonneg (y-x)]
  have hp : scPath (fun _ => 0) Y z U (fun i _ => scGlobal g 0 - g i 0) 4 := by
    refine ⟨fun i w => rfl, ?_⟩
    intro i k w
    fin_cases k
    simp [Y, z, U, scGlobal, scAvgOne, g]
  have bad := (h ℝ Bool Bool scFair 1 1 (by decide) (by decide) f g L U z 0 Y 1 (1/8) 1 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by left; norm_num) hh hs
    (by intro i x y; simp [g]) hn hp Integrable.of_finite Integrable.of_finite).1
  dsimp only at bad
  simp only [scFairMean, scLoss, scAvgOne, f, Y, c] at bad
  norm_num at bad

def claim_24 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω T : Type) [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (N K : ℕ), 0 < N → 0 < K →
  ∀ (f : Fin N → E → ℝ) (g : Fin N → E → E) (L : Fin N → E → T → ℝ)
    (U : Fin N → E → T → E) (z : Fin N × Fin K → Ω → T)
    (x : E) (Y : Fin N → ℕ → Ω → E) (a : E) (β δ σ μ η : ℝ),
    0 < β → 0 ≤ δ → 0 ≤ σ → 0 ≤ μ → 0 < η →
    10 * β * η ≤ 1 → 22 * δ * K * η ≤ 1 → μ * K * η ≤ 1 →
    scBHD g δ → (μ = 0 ∨ scConv f g μ) →
    scSmooth f g β → scQuad g → scNoise P z f g L U σ →
    scPath (fun _ => x) Y z U (fun i _ => scGlobal g x - g i x) η →
    scGlobal g a = 0 →
    (∀ i (k : ℕ), k ≤ K → Integrable (Y i k) P ∧
      Integrable (fun w => scLoss f (Y i k w)) P ∧
      Integrable (fun w => ‖Y i k w - x‖ ^ 2) P ∧
      Integrable (fun w => ‖scGlobal g (Y i k w)‖ ^ 2) P) →
    ∀ (i : Fin N) (k : ℕ), 1 ≤ k → k ≤ K →
    let c := fun j => δ * (1 + 1 / (K : ℝ)) ^ (K - j : ℕ)
    let m := fun j => ∫ w, Y i j w ∂P
    let ξ := fun j => (∫ w, scLoss f (Y i j w) ∂P) - scLoss f a +
      c j * (∫ w, ‖Y i j w - x‖ ^ 2 ∂P)
    let ξm := fun j => scLoss f (m j) - scLoss f a + c j * ‖m j - x‖ ^ 2
    ξ k ≤ (1 - μ * η / 6) * ξ (k-1) - η / 6 *
      (∫ w, ‖scGlobal g (Y i (k-1) w)‖ ^ 2 ∂P) + 7 * β * η ^ 2 * σ ^ 2 ∧
    ξm k ≤ (1 - μ * η / 6) * ξm (k-1) - η / 6 * ‖scGlobal g (m (k-1))‖ ^ 2

noncomputable def scRound {d N : ℕ} (g : Fin N → ScVec d → ScVec d)
    (K : ℕ) (η : ℕ → ℝ) (w : Fin N → ℝ) (x : ScVec d) : ℕ → ScVec d
  | 0 => x
  | r+1 => let u := scRound g K η w x r
           ∑ i, w i • ((fun y => y - η (r+1) • g i y)^[K] u)

def scHard {d N : ℕ} (f : Fin N → ScVec d → ℝ) (g : Fin N → ScVec d → ScVec d)
    (a x : ScVec d) (μ G B β : ℝ) : Prop :=
  1 ≤ B ∧ 0 < β ∧ scSmooth f g β ∧ scConv f g μ ∧ scBGD f g a G B β ∧
  (∀ y, scLoss f a ≤ scLoss f y) ∧ scLoss f a < scLoss f x

def claim_26 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ G μ : ℝ, 0 < G → 0 < μ →
    ∃ (d N : ℕ) (f : Fin N → ScVec d → ℝ) (g : Fin N → ScVec d → ScVec d)
      (a x : ScVec d) (B β : ℝ), 0 < d ∧ 0 < N ∧ scHard f g a x μ G B β ∧
      ∀ (K R : ℕ) (η : ℕ → ℝ), 2 ≤ K → 1 ≤ R →
        (∀ j, 1 ≤ j → j ≤ R → 0 < η j ∧ η j ≤ 1 / μ) →
        ∀ r, 1 ≤ r → r ≤ R →
          c * (G ^ 2 / (μ * (R : ℝ) ^ 2)) ≤
            scLoss f (scRound g K η (fun _ => (N : ℝ)⁻¹) x r) - scLoss f a

def claim_27 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ G μ : ℝ, 0 < G → 0 < μ →
    ∃ (d N : ℕ) (f : Fin N → ScVec d → ℝ) (g : Fin N → ScVec d → ScVec d)
      (a x : ScVec d) (B β : ℝ), 0 < d ∧ 0 < N ∧ scHard f g a x μ G B β ∧
      ∀ (K R : ℕ) (w : Fin N → ℝ) (η : ℕ → ℝ), 2 ≤ K → 1 ≤ R →
        (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        (∀ j, 1 ≤ j → j ≤ R → 0 < η j ∧ η j ≤ 1 / μ) →
        ∀ r, 1 ≤ r → r ≤ R →
          c * min (scLoss f x - scLoss f a) (G ^ 2 / (μ * (R : ℝ) ^ 2)) ≤
            scLoss f (scRound g K η w x r) - scLoss f a

def claim_25 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω T : Type) [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (N K : ℕ), 0 < N → 0 < K →
  ∀ (f : Fin N → E → ℝ) (g : Fin N → E → E) (L : Fin N → E → T → ℝ)
    (U : Fin N → E → T → E) (z : Fin N × Fin K → Ω → T)
    (x : E) (Y : Fin N → ℕ → Ω → E) (Z : Ω → Fin N → ℕ → Ω → E)
    (b β δ σ μ η : ℝ),
    0 < β → 0 ≤ δ → 0 ≤ σ → 0 ≤ μ → 0 < η →
    10 * β * η ≤ 1 → 21 * δ * K * η ≤ 1 → 10 * μ * K * η ≤ 1 →
    scBHD g δ → (μ = 0 ∨ scConv f g μ) →
    scSmooth f g β → scQuad g → scNoise P z f g L U σ →
    scPath (fun _ => x) Y z U (fun i _ => scGlobal g x - g i x) η →
    let X := fun w => scAvg (fun i => Y i K w)
    let V := fun w k v => scAvg (fun i => Z w i k v)
    (∀ w, scPath (fun _ => X w) (Z w) z U (fun i _ => scGlobal g (X w) - g i (X w)) η) →
    Integrable X P → (∀ w, Integrable (V w K) P) →
    (∀ w (k : Fin K), Integrable (fun v => ‖scGlobal g (V w (k.val+1) v)‖ ^ 2) P) →
    (∀ᵐ w ∂P, b ≤ scLoss f (X w) ∧ ∀ᵐ v ∂P, b ≤ scLoss f (V w K v)) →
    let W := fun k : ℕ => ((1 - μ * η / 6)⁻¹) ^ k
    ∀ᵐ w ∂P, η / 6 * (∑ k ∈ range K, W k *
      ∫ v, ‖scGlobal g (V w (k+1) v)‖ ^ 2 ∂P) ≤
      scLoss f (∫ t, X t ∂P) - b - W (K-1) * (scLoss f (∫ v, V w K v ∂P) - b) +
        ∑ k ∈ range K, W k * 8 * η * (σ ^ 2 / N)

noncomputable def scRare : Measure Bool :=
  (400 : ℝ≥0∞)⁻¹ • ((399 : ℝ≥0∞) • Measure.dirac false + Measure.dirac true)

theorem scRareProb : IsProbabilityMeasure scRare := by
  constructor
  rw [scRare, Measure.smul_apply, smul_eq_mul, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, measure_univ, measure_univ, mul_one]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

theorem scRareMean (f : Bool → ℝ) :
    (∫ w, f w ∂scRare) = (399 * f false + f true) / 400 := by
  unfold scRare
  rw [integral_smul_measure, integral_add_measure
    (Integrable.of_finite.smul_measure (by finiteness)) Integrable.of_finite,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num
  ring

theorem refute_claim_25 : ¬ claim_25 := by
  intro h
  have : IsProbabilityMeasure scRare := scRareProb
  let c : Bool → ℝ := fun w => if w then 399 else -1
  let f : Fin 1 → ℝ → ℝ := fun _ t => t ^ 2 / 2
  let g : Fin 1 → ℝ → ℝ := fun _ t => t
  let L : Fin 1 → ℝ → Bool → ℝ := fun _ t w => t ^ 2 / 2 + t * c w
  let U : Fin 1 → ℝ → Bool → ℝ := fun _ t w => t + c w
  let z : Fin 1 × Fin 1 → Bool → Bool := fun _ w => w
  let Y : Fin 1 → ℕ → Bool → ℝ := fun _ k w => if k = 0 then 0 else -(c w / 10)
  let Z : Bool → Fin 1 → ℕ → Bool → ℝ := fun w _ k v =>
    if k = 0 then Y 0 1 w else Y 0 1 w - (Y 0 1 w + c v) / 10
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    convert ((hasDerivAt_id' x).pow 2).div_const (2 : ℝ) using 1
    norm_num
  have hs : scSmooth f g 1 := by
    refine ⟨fun i x => ?_, by simp [g]⟩
    simpa [f, g] using (hd x).hasGradientAt
  have hn : scNoise scRare z f g L U 20 := by
    refine ⟨scIndOne _ _, fun _ => measurable_id, fun _ _ _ => rfl, ?_, ?_⟩
    · intro i x w
      simpa [L, U] using! ((hd x).add ((hasDerivAt_id' x).mul_const (c w))).hasGradientAt
    · intro i k x
      refine ⟨Integrable.of_finite, ?_, Integrable.of_finite, ?_, Integrable.of_finite, ?_⟩
      all_goals rw [scRareMean]
      all_goals norm_num [z, f, g, U, L, c, Real.norm_eq_abs]
      all_goals ring
  have hh : scBHD g (1/8) := by
    intro i x y
    simp only [scGlobal, scAvgOne, g, sub_self, norm_zero, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    constructor
    · positivity
    · nlinarith [sq_nonneg (y-x)]
  have cv : scConv f g 1 := by
    intro i x y
    simp only [f, g, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    linarith
  have hp : scPath (fun _ => 0) Y z U (fun i _ => scGlobal g 0 - g i 0) (1/10) := by
    refine ⟨fun i w => rfl, ?_⟩
    intro i k w
    fin_cases k
    simp [Y, z, U, scGlobal, scAvgOne, g]
    ring
  have bad := h ℝ Bool Bool scRare 1 1 (by decide) (by decide) f g L U z 0 Y Z 0 1 (1/8) 20 1 (1/10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hh (Or.inr cv) hs (by intro i x y; simp [g]) hn hp
    (by
      intro w
      constructor
      · intro i v; simp [Z, scAvgOne]
      · intro i k v
        fin_cases k
        simp [Z, z, U, scGlobal, scAvgOne, g]
        ring)
    Integrable.of_finite (fun _ => Integrable.of_finite) (fun _ _ => Integrable.of_finite)
    (ae_of_all _ (fun w => ⟨by simp only [scLoss, scAvgOne, f]; positivity,
      ae_of_all _ (fun v => by simp only [scLoss, scAvgOne, f]; positivity)⟩))
  have ht : scRare {true} ≠ 0 := by simp [scRare, Set.indicator]
  have hx := (ae_iff_of_countable.mp bad) true ht
  simp only [sum_range_one, scRareMean, scGlobal, scLoss, scAvgOne, g, f, Y, Z, c] at hx
  norm_num [Real.norm_eq_abs] at hx

noncomputable def scSz (t : ℝ) := if t = 0 then (0 : ℝ) else |Real.log (|t|)|

def scTarget {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) (K R : ℕ)
    (g : Fin N → E → E) (Y : ℝ → ℕ → Fin N → ℕ → Ω → E) (β δ μ A : ℝ) : Prop :=
  ∃ (η : ℝ) (p : Fin R → Fin K → ℝ), 0 < η ∧ 10 * β * η ≤ 1 ∧
    22 * δ * K * η ≤ 1 ∧ 10 * μ * K * η ≤ 1 ∧
    (∀ r k, 0 ≤ p r k) ∧ (∑ r, ∑ k, p r k) = 1 ∧
    (∑ r, ∑ k, p r k * ∫ w,
       ‖scGlobal g (scAvg (fun i => Y η r.val i (k.val+1) w))‖ ^ 2 ∂P) ≤ A

def claim_28 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ,
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω T : Type) [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (N K R : ℕ), 0 < N → 0 < K → 1 ≤ R →
  ∀ (f : Fin N → E → ℝ) (g : Fin N → E → E) (L : Fin N → E → T → ℝ)
    (U : Fin N → E → T → E) (z : Fin N → ℕ → Ω → T) (x : E)
    (X : ℝ → ℕ → Ω → E) (Y : ℝ → ℕ → Fin N → ℕ → Ω → E) (β δ σ : ℝ),
    0 < β → 0 ≤ δ → 0 ≤ σ → scSmooth f g β → scQuad g → scBHD g δ →
    scNoise (K := R*K) P (fun j => z j.1 j.2.val) f g L U σ →
    (∀ η : ℝ, 0 < η → (∀ w, X η 0 w = x) ∧ ∀ r : ℕ, r < R →
      scPath (K := K) (X η r) (Y η r) (fun j => z j.1 (r*K + j.2.val)) U
        (fun i w => scGlobal g (X η r w) - g i (X η r w)) η ∧
      (∀ w, X η (r+1) w = scAvg (fun i => Y η r i K w)) ∧
      ∀ k : Fin K, Integrable
        (fun w => ‖scGlobal g (scAvg (fun i => Y η r i (k.val+1) w))‖ ^ 2) P) →
    (∀ (μ : ℝ) (a : E), 0 < μ → scConv f g μ →
      (∀ y, scLoss f a ≤ scLoss f y) →
      max (20*β/μ) (max ((44*δ*K + 20*μ*K)/μ) (20*K)) ≤ (R : ℝ) →
      let D := ‖x-a‖
      let H := 1 + scSz β + scSz δ + scSz μ + scSz D + scSz σ + scSz R + scSz K + scSz N
      scTarget P K R g Y β δ μ (C * H ^ q *
        (β*σ^2 / (μ*R*K*N) + μ*D^2 * Real.exp (-(μ/(20*β+44*δ*K+20*μ*K))*R*K)))) ∧
    (∀ b : ℝ, scWeak (scLoss f) δ → b ≤ scLoss f x →
      (∀ η : ℝ, 0 < η → 10*β*η ≤ 1 → 22*δ*K*η ≤ 1 →
        ∀ᵐ w ∂P, b ≤ scLoss f (X η R w)) →
      let F := scLoss f x - b
      scTarget P K R g Y β δ 0 (C * (σ * Real.sqrt (β*F) / Real.sqrt ((R:ℝ)*K*N) +
        (β+δ*K)*F / ((R:ℝ)*K))))

theorem refute_claim_28 : ¬ claim_28 := by
  rintro ⟨C, _, q, h⟩
  have : IsProbabilityMeasure scFair := scFairProb
  let c : Bool → ℝ := fun w => if w then 1 else -1
  let f : Fin 1 → ℝ → ℝ := fun _ t => t ^ 2 / 2
  let g : Fin 1 → ℝ → ℝ := fun _ t => t
  let L : Fin 1 → ℝ → Bool → ℝ := fun _ t w => t ^ 2 / 2 + t * c w
  let U : Fin 1 → ℝ → Bool → ℝ := fun _ t w => t + c w
  let z : Fin 1 × Fin 1 → Bool → Bool := fun _ w => w
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    convert ((hasDerivAt_id' x).pow 2).div_const (2 : ℝ) using 1
    norm_num
  have hs : scSmooth f g 1 := by
    refine ⟨fun i x => ?_, by simp [g]⟩
    simpa [f, g] using (hd x).hasGradientAt
  have hn : scNoise scFair z f g L U 1 := by
    refine ⟨scIndOne _ _, fun _ => measurable_id, fun _ _ _ => rfl, ?_, ?_⟩
    · intro i x w
      simpa [L, U] using! ((hd x).add ((hasDerivAt_id' x).mul_const (c w))).hasGradientAt
    · intro i k x
      refine ⟨Integrable.of_finite, ?_, Integrable.of_finite, ?_, Integrable.of_finite, ?_⟩
      all_goals rw [scFairMean]
      all_goals norm_num [z, f, g, U, L, c, Real.norm_eq_abs]
      all_goals ring
  have hh : scBHD g (1/8) := by
    intro i x y
    simp only [scGlobal, scAvgOne, g, sub_self, norm_zero, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    constructor
    · positivity
    · nlinarith [sq_nonneg (y-x)]
  let Y : ℝ → ℕ → Fin 1 → ℕ → Bool → ℝ :=
    fun η _ _ k w => if k = 0 then 0 else -η * c w
  let X : ℝ → ℕ → Bool → ℝ := fun η r w => if r = 0 then 0 else -η * c w
  have weak : scWeak (scLoss f) (1/8) := by
    intro t
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [scLoss, scAvgOne, f, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have eb : b = 1-a := by linarith
    subst b
    linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))]
  have hx := h ℝ Bool Bool scFair 1 1 1 (by decide) (by decide) (by decide) f g L U
    (fun _ _ w => w) 0 X Y 1 (1/8) 1 (by norm_num) (by norm_num) (by norm_num)
    hs (by intro i x y; simp [g]) hh hn
    (by
      intro η _
      refine ⟨fun w => rfl, ?_⟩
      intro r hr
      have er : r = 0 := by omega
      subst r
      refine ⟨⟨fun _ _ => rfl, ?_⟩, ?_, fun _ => Integrable.of_finite⟩
      · intro i k w
        fin_cases k
        simp [Y, U, scGlobal, scAvgOne, g]
      · intro w; simp [X, Y, scAvgOne])
  obtain ⟨η, p, hη, _, _, _, _, hsum, risk⟩ :=
    hx.2 0 weak (by simp [scLoss, scAvgOne, f]) (fun _ _ _ _ =>
      ae_of_all _ (fun w => by simp only [scLoss, scAvgOne, f]; positivity))
  simp at hsum
  simp only [scFairMean, scGlobal, scLoss, scAvgOne, g, f, Y, c] at risk
  norm_num [hsum, Real.norm_eq_abs, sq_abs] at risk
  nlinarith [sq_pos_of_pos hη]

end Audit.A3673
