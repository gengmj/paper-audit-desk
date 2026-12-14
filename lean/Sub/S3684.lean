import Mathlib.Analysis.InnerProductSpace.PiL2
import Audit.A3673

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3684

open Audit.A3673 Finset
open scoped RealInnerProductSpace

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem twoNegPow (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (K : ℕ) (hk : 2 ≤ K) :
    -(1/64 : ℝ) ≤ (1 - 5/4*t)^K ∧ (1 - 5/4*t)^K ≤ 1 := by
  let p := 1 - 5/4*t
  have hp : |p| ≤ 1 := abs_le.mpr (by unfold p; constructor <;> linarith)
  have hu : p^K ≤ 1 := (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hp)
  refine ⟨?_, hu⟩
  change -(1/64 : ℝ) ≤ p^K
  rcases le_total 0 p with h | h
  · exact le_trans (by norm_num : -(1/64 : ℝ) ≤ 0) (pow_nonneg h _)
  by_cases he : K = 2
  · rw [he]; nlinarith [sq_nonneg p]
  have hq : |p| ≤ 1/4 := by rw [abs_of_nonpos h]; unfold p; linarith
  have ha : |p^K| ≤ (1/4 : ℝ)^3 := by
    rw [abs_pow]
    exact (pow_le_pow_of_le_one (abs_nonneg _) hp (show 3 ≤ K by omega)).trans
      (pow_le_pow_left₀ (abs_nonneg _) hq _)
  linarith [(abs_le.mp ha).1]

theorem twoDiffBound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (K : ℕ) (hk : 2 ≤ K) :
    (1-(1-t)^K)^2 / 25 ≤ (1-(1-t)^K) - 4/5*(1-(1-5/4*t)^K) := by
  have hq : 0 ≤ 1-t := by linarith
  have hq' : 1-t ≤ 1 := by linarith
  by_cases hp : 0 ≤ 1-5/4*t
  · induction K, hk using Nat.le_induction with
    | base =>
      have h : (2-t)^2 ≤ 4 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t), sq_nonneg t]
    | succ n hn ih =>
      have hs : 0 ≤ 1-(1-t)^n := sub_nonneg.mpr (pow_le_one₀ hq hq')
      have hst : t ≤ 1-(1-t)^n := by
        have := pow_le_pow_of_le_one hq hq' (show 1 ≤ n by omega)
        rw [pow_one] at this
        linarith
      have hs' : 1-(1-t)^n ≤ 1 := sub_le_self _ (pow_nonneg hq _)
      have hfac : (1-t)^2 - (1-5/4*t) ≤ t := by nlinarith
      have h0 := mul_le_mul_of_nonneg_right hfac (sq_nonneg (1-(1-t)^n))
      have h1 := mul_le_mul_of_nonneg_left hs' (mul_nonneg ht hs)
      have h2 := mul_le_mul_of_nonneg_left hst ht
      have h3 := mul_le_mul_of_nonneg_right hq' (mul_nonneg ht hs)
      rw [pow_succ (1-t) n, pow_succ (1-5/4*t) n]
      linarith only [mul_le_mul_of_nonneg_left ih hp, h0,h1,h2,h3, mul_nonneg ht hs]
  · have h0 := pow_nonneg hq K
    have h1 := pow_le_pow_of_le_one hq hq' hk
    have h2 : (1-t)^2 ≤ 1/25 := by nlinarith
    have h3 := (twoNegPow t ht ht' K hk).1
    have hx : (1-(1-t)^K)^2 ≤ 1 := by nlinarith
    linarith

theorem twoStep (u t w r : ℝ) (K : ℕ) (hk : 2 ≤ K) (hr : 1 ≤ r)
    (hu : 1/(256*r) ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    let a := (1-t)^K
    let b := (1-5/4*t)^K
    let z := w * (b*u - 4/5*(1-b)) + (1-w) * (a*u + 1-a)
    1/(256*(r+1)) ≤ z ∧ z ≤ 1 := by
  intro a b z
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  have ha : 0 ≤ a := pow_nonneg (by linarith) _
  have ha' : a ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hb : -(1/64 : ℝ) ≤ b := (twoNegPow t ht ht' K hk).1
  have hb' : b ≤ 1 := (twoNegPow t ht ht' K hk).2
  have hD : (1-a)^2 / 25 ≤ 1-a-4/5*(1-b) := twoDiffBound t ht ht' K hk
  have hfast : b*u - 4/5*(1-b) ≤ u := by
    linarith [mul_le_mul_of_nonneg_right hb' hu0]
  have hslow : u ≤ a*u + 1-a := by
    linarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hu')]
  have hslow' : a*u+1-a ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hu' ha]
  constructor
  · have hlow : (a+b)/2*u + (1-a)^2/50 ≤ z := by
      unfold z
      linarith only [hD, mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr (hfast.trans hslow))]
    apply le_trans _ hlow
    by_cases hs : 4/5 ≤ 1-a
    · have hsq : (4/5 : ℝ)^2 ≤ (1-a)^2 := by nlinarith
      have htiny : 1/(256*(r+1)) ≤ (1:ℝ)/256 :=
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
      linarith only [mul_le_mul_of_nonneg_right hb hu0, mul_nonneg ha hu0, hu', hsq, htiny]
    · have hp : 0 ≤ (a+b)/2 := by linarith [sq_nonneg (1-a)]
      have hlin : 1-9/8*(1-a) ≤ (a+b)/2 := by linarith [sq_nonneg (1-a)]
      have hstep : 1/(256*(r+1)) ≤ (1-9/8*(1-a)) * (1/(256*r)) + (1-a)^2/50 := by
        field_simp
        linarith only [sq_nonneg (2*(1-a)*(r+1)-1),
          mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg (by linarith : 0 ≤ r+1) (sq_nonneg (1-a))),
          sq_nonneg ((1-a)*(r+1)), show (0:ℝ) ≤ 1 by norm_num]
      exact hstep.trans (add_le_add_left ((mul_le_mul_of_nonneg_right hlin
        (by positivity : 0 ≤ 1/(256*r))).trans (mul_le_mul_of_nonneg_left hu hp)) _)
  · unfold z
    linarith only [mul_le_mul_of_nonneg_left (hfast.trans hu') hw,
      mul_le_mul_of_nonneg_left hslow' (by linarith : 0 ≤ 1-w)]

noncomputable def tbA (μ : ℝ) (i j : Fin 2) := if j = i then 5/4*μ else μ

noncomputable def tbB (G : ℝ) (i j : Fin 2) := if j = i then G/2 else -(G/2)

noncomputable def tbF (G μ : ℝ) (i : Fin 2) (x : ScVec 2) :=
  tbA μ i 0 / 2 * x 0 ^ 2 + tbB G i 0 * x 0 +
    (tbA μ i 1 / 2 * x 1 ^ 2 + tbB G i 1 * x 1)

noncomputable def tbG (G μ : ℝ) (i : Fin 2) (x : ScVec 2) : ScVec 2 :=
  WithLp.toLp 2 fun j => tbA μ i j * x j + tbB G i j

noncomputable def tbX (G μ : ℝ) : ScVec 2 := WithLp.toLp 2 fun _ => G / (2*μ)

theorem tbGval (G μ : ℝ) (i j : Fin 2) (x : ScVec 2) :
    tbG G μ i x j = tbA μ i j * x j + tbB G i j := rfl

theorem tbGradient (G μ : ℝ) (i : Fin 2) (x : ScVec 2) :
    HasGradientAt (tbF G μ i) (tbG G μ i x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hi (j : Fin 2) :
      HasFDerivAt (fun v : ScVec 2 => tbA μ i j / 2 * v j ^ 2 + tbB G i j * v j)
        ((tbA μ i j * x j + tbB G i j) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j) x := by
    have hj : HasFDerivAt (fun v : ScVec 2 => v j) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).hasFDerivAt
    convert (((hj.pow 2).const_mul (tbA μ i j / 2)).add (hj.const_mul (tbB G i j))) using 1
    apply ContinuousLinearMap.ext
    intro y
    norm_num [smul_eq_mul]
    ring
  have he : (InnerProductSpace.toDual ℝ (ScVec 2)) (tbG G μ i x) =
      (tbA μ i 0 * x 0 + tbB G i 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
      (tbA μ i 1 * x 1 + tbB G i 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := by
    apply ContinuousLinearMap.ext
    intro y
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Real.inner_apply, Real.inner_apply]
    rfl
  rw [he]
  exact (hi 0).add (hi 1)

theorem tbNorm (x : ScVec 2) : ‖x‖ ^ 2 = (x 0)^2 + (x 1)^2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]

theorem tbGap (G μ : ℝ) (x : ScVec 2) :
    scLoss (tbF G μ) x - scLoss (tbF G μ) 0 = 9/16 * μ * ((x 0)^2 + (x 1)^2) := by
  norm_num [scLoss, scAvg, Fin.sum_univ_two, tbF, tbA, tbB]
  ring

theorem tbInstance (G μ : ℝ) (hg : 0 < G) (hm : 0 < μ) :
    scHard (tbF G μ) (tbG G μ) 0 (tbX G μ) μ G 2 (2*μ) := by
  refine ⟨by norm_num, by positivity, ⟨tbGradient G μ, ?_⟩, ?_, Or.inr ?_, ?_, ?_⟩
  · intro i x y
    have hu := mul_nonneg (sq_nonneg μ) (sq_nonneg (x 0-y 0))
    have hv := mul_nonneg (sq_nonneg μ) (sq_nonneg (x 1-y 1))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, tbNorm, tbNorm]
    fin_cases i <;>
      norm_num [PiLp.sub_apply, tbGval, tbA, tbB] <;> linarith only [hu,hv]
  · intro i x y
    have hu := mul_nonneg hm.le (sq_nonneg (x 0-y 0))
    have hv := mul_nonneg hm.le (sq_nonneg (x 1-y 1))
    rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply, tbNorm]
    fin_cases i <;> norm_num [PiLp.sub_apply, tbGval, tbF, tbA, tbB] <;> linarith only [hu,hv]
  · intro x
    change scAvg (fun i => ‖tbG G μ i x‖ ^ 2) ≤ G^2 + 2*(2*μ)*2^2*
      (scLoss (tbF G μ) x - scLoss (tbF G μ) 0)
    rw [tbGap]
    norm_num [scAvg, Fin.sum_univ_two, tbNorm, tbGval, tbA, tbB]
    linarith only [sq_nonneg G, sq_nonneg (μ*x 0), sq_nonneg (μ*x 1),
      sq_nonneg (μ*x 0 - G), sq_nonneg (μ*x 1 - G)]
  · intro y
    apply sub_nonneg.mp
    rw [tbGap]
    positivity
  · apply sub_pos.mp
    rw [tbGap]
    change 0 < 9/16*μ*((G/(2*μ))^2+(G/(2*μ))^2)
    positivity

noncomputable def tbVal (G μ : ℝ) (j : Fin 2) (x : ScVec 2) := 2 * μ * x j / G

theorem tbLocal (G μ η : ℝ) (hg : 0 < G) (i j : Fin 2) (x : ScVec 2) (K : ℕ) :
    tbVal G μ j ((fun y => y - η • tbG G μ i y)^[K] x) =
    if j = i then
      (1-5/4*(μ*η))^K * tbVal G μ j x - 4/5 * (1-(1-5/4*(μ*η))^K)
    else (1-μ*η)^K * tbVal G μ j x + 1-(1-μ*η)^K := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ (1-5/4*(μ*η)), pow_succ (1-μ*η)]
    let y := (fun v => v - η • tbG G μ i v)^[n] x
    change tbVal G μ j (y - η • tbG G μ i y) = _
    change tbVal G μ j y = _ at ih
    by_cases he : j = i
    · have step : tbVal G μ j (y - η • tbG G μ i y) =
          (1 - 5/4*(μ*η)) * tbVal G μ j y - μ*η := by
        simp only [tbVal, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tbGval, tbA, tbB, he, ↓reduceIte]
        field_simp
        ring
      rw [step, ih]
      simp only [he, ↓reduceIte]
      ring
    · have step : tbVal G μ j (y - η • tbG G μ i y) =
          (1-μ*η) * tbVal G μ j y + μ*η := by
        simp only [tbVal, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tbGval, tbA, tbB, he, ↓reduceIte]
        field_simp
        ring
      rw [step, ih]
      simp only [he, ↓reduceIte]
      ring

theorem tbRoundStep (G μ : ℝ) (hg : 0 < G) (K : ℕ) (η : ℕ → ℝ) (w : Fin 2 → ℝ)
    (hw : (∑ i, w i) = 1) (x : ScVec 2) (j : Fin 2) (r : ℕ) :
    let u := tbVal G μ j (scRound (tbG G μ) K η w x r)
    let t := μ * η (r+1)
    let a := (1-t)^K
    let b := (1-5/4*t)^K
    tbVal G μ j (scRound (tbG G μ) K η w x (r+1)) =
      w j * (b*u-4/5*(1-b)) + (1-w j)*(a*u+1-a) := by
  intro u t a b
  have lin (y z : ScVec 2) : tbVal G μ j (w 0 • y + w 1 • z) =
      w 0 * tbVal G μ j y + w 1 * tbVal G μ j z := by
    simp only [tbVal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [scRound, Fin.sum_univ_two, lin, tbLocal G μ _ hg, tbLocal G μ _ hg]
  rw [Fin.sum_univ_two] at hw
  change w 0 * (if j = 0 then b*u-4/5*(1-b) else a*u+1-a) +
      w 1 * (if j = 1 then b*u-4/5*(1-b) else a*u+1-a) = _
  fin_cases j
  · norm_num
    rw [show w 1 = 1-w 0 by linarith]
    exact Or.inl rfl
  · norm_num
    rw [show w 0 = 1-w 1 by linarith]
    ring

theorem tbBound (G μ : ℝ) (hg : 0 < G) (hm : 0 < μ) (K R : ℕ)
    (w : Fin 2 → ℝ) (η : ℕ → ℝ) (hk : 2 ≤ K) (hr : 1 ≤ R)
    (hw0 : ∀ i, 0 ≤ w i) (hw : (∑ i, w i) = 1)
    (he : ∀ j, 1 ≤ j → j ≤ R → 0 < η j ∧ η j ≤ 1 / μ)
    (r : ℕ) (hR : r ≤ R) :
    1/2097152 * (G ^ 2 / (μ * (R : ℝ) ^ 2)) ≤
      scLoss (tbF G μ) (scRound (tbG G μ) K η w (tbX G μ) r) - scLoss (tbF G μ) 0 := by
  obtain ⟨j,hj⟩ : ∃ j, w j ≤ 1/2 := by
    rw [Fin.sum_univ_two] at hw
    by_cases h0 : w 0 ≤ 1/2
    · exact ⟨0, h0⟩
    · exact ⟨1, by linarith⟩
  let u := fun n => tbVal G μ j (scRound (tbG G μ) K η w (tbX G μ) n)
  have seq (n : ℕ) (hn : n ≤ R) : 1/(256*((n:ℝ)+1)) ≤ u n ∧ u n ≤ 1 := by
    induction n with
    | zero =>
      have hu0 : u 0 = 1 := by
        unfold u
        rw [scRound]
        change 2*μ*(G/(2*μ))/G = 1
        field_simp
      norm_num [hu0]
    | succ n ih =>
      obtain ⟨pos,cap⟩ := he (n+1) (by omega) hn
      obtain ⟨lo,hi⟩ := ih (by omega)
      have hnext := twoStep (u n) (μ * η (n+1)) (w j) (n+1) K hk
        (by simp) lo hi (mul_pos hm pos).le
        (by linarith only [(le_div_iff₀ hm).mp cap]) (hw0 _) hj
      unfold u
      rw [tbRoundStep G μ hg K η w hw]
      push_cast
      exact hnext
  have hpos : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have hR' : 0 < (R : ℝ) := by linarith
  have hsmall : (r : ℝ) ≤ R := by exact_mod_cast hR
  have lb : 1/(512*(R:ℝ)) ≤ u r := by
    apply le_trans _ (seq r hR).1
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  let y := scRound (tbG G μ) K η w (tbX G μ) r
  change 1/(512*(R:ℝ)) ≤ 2*μ*(y j)/G at lb
  have hy : G ≤ 1024 * μ * R * y j := by
    linarith only [(div_le_div_iff₀ (by positivity : 0 < 512*(R:ℝ)) hg).mp lb]
  have hy2 := pow_le_pow_left₀ hg.le hy 2
  rw [tbGap]
  change 1/2097152 * (G^2/(μ*(R:ℝ)^2)) ≤ 9/16*μ*((y 0)^2 + (y 1)^2)
  have hxy : (y j)^2 ≤ (y 0)^2 + (y 1)^2 := by
    fin_cases j <;> simp [sq_nonneg]
  have hc := mul_le_mul_of_nonneg_left hxy (sq_nonneg (1024*μ*R))
  field_simp
  linarith only [hy2, hc, sq_nonneg G]

theorem prove_claim_26 : Audit.A3673.claim_26 := by
  refine ⟨1/2097152, by norm_num, ?_⟩
  intro G μ hg hm
  refine ⟨2, 2, tbF G μ, tbG G μ, 0, tbX G μ, 2, 2*μ, by decide, by decide,
    tbInstance G μ hg hm, ?_⟩
  intro K R η hk hr he r _ hR
  exact tbBound G μ hg hm K R (fun _ => (↑(2:ℕ) : ℝ)⁻¹) η hk hr
    (by intro i; norm_num) (by norm_num [Fin.sum_univ_two]) he r hR

theorem prove_claim_27 : Audit.A3673.claim_27 := by
  refine ⟨1/2097152, by norm_num, ?_⟩
  intro G μ hg hm
  refine ⟨2, 2, tbF G μ, tbG G μ, 0, tbX G μ, 2, 2*μ, by decide, by decide,
    tbInstance G μ hg hm, ?_⟩
  intro K R w η hk hr hw0 hw he r _ hR
  exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    (tbBound G μ hg hm K R w η hk hr hw0 hw he r hR)

-- A2 formulates delta as an upper bound. This example uses a nonminimal bound.
-- It does not address the extra restriction delta ≤ 2 beta invoked inside the proof.
theorem refute_claim_24 : ¬ Audit.A3673.claim_24 := by
  intro h
  have : IsProbabilityMeasure scFair := scFairProb
  let c : Bool → ℝ := fun w => if w then 1 else -1
  let f : Fin 1 → ℝ → ℝ := fun _ t => t ^ 2 / 2
  let g : Fin 1 → ℝ → ℝ := fun _ t => t
  let L : Fin 1 → ℝ → Bool → ℝ := fun _ t w => t ^ 2 / 2 + t * c w
  let U : Fin 1 → ℝ → Bool → ℝ := fun _ t w => t + c w
  let z : Fin 1 × Fin 1 → Bool → Bool := fun _ w => w
  let Y : Fin 1 → ℕ → Bool → ℝ := fun _ k w => if k = 0 then 0 else -(c w / 176)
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
  have hh : scBHD g 8 := by
    intro i x y
    simp only [scGlobal, scAvgOne, g, sub_self, norm_zero, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    constructor
    · positivity
    · nlinarith [sq_nonneg (y-x)]
  have cv : scConv f g 1 := by
    intro i x y
    simp only [f, g, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    linarith
  have hp : scPath (fun _ => 0) Y z U (fun i _ => scGlobal g 0 - g i 0) (1/176) := by
    refine ⟨fun i w => rfl, ?_⟩
    intro i k w
    fin_cases k
    simp [Y, z, U, scGlobal, scAvgOne, g]
    ring
  have bad := (h ℝ Bool Bool scFair 1 1 (by decide) (by decide) f g L U z 0 Y 0 1 8 1 1 (1/176)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hh (Or.inr cv) hs (by intro i x y; simp [g]) hn hp
    (by simp [scGlobal, scAvgOne, g]) (fun _ _ _ =>
       ⟨Integrable.of_finite, Integrable.of_finite, Integrable.of_finite, Integrable.of_finite⟩)
    0 1 (by decide) (by decide)).1
  dsimp only at bad
  simp only [scFairMean, scGlobal, scLoss, scAvgOne, g, f, Y, c] at bad
  norm_num [Real.norm_eq_abs] at bad

end Sub.S3684
