import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.PSeries
import Mathlib.Logic.Equiv.Fin.Rotate

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696

open scoped RealInnerProductSpace
open Finset

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {m p n : ℕ}

def OnSet (T : Finset (Fin m)) (x : Vec m) : Prop :=
  ∀ j, j ∉ T → x j = 0

def Sparse (s : ℕ) (x : Vec m) : Prop :=
  ∃ T : Finset (Fin m), T.card ≤ s ∧ OnSet T x

noncomputable def lOne (x : Vec m) : ℝ := ∑ j, |x j|

noncomputable def cut (T : Finset (Fin m)) (x : Vec m) : Vec m :=
  WithLp.toLp 2 (fun j => if j ∈ T then x j else 0)

noncomputable def column (F : Vec m →ₗ[ℝ] Vec p) (j : Fin m) : Vec p :=
  F (EuclideanSpace.single j 1)

def RIP (F : Vec m →ₗ[ℝ] Vec p) (s : ℕ) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ x : Vec m, Sparse s x →
    (1-d) * ‖x‖^2 ≤ ‖F x‖^2 ∧ ‖F x‖^2 ≤ (1+d) * ‖x‖^2

def ROP (F : Vec m →ₗ[ℝ] Vec p) (s t : ℕ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ T U : Finset (Fin m), T.card ≤ s → U.card ≤ t → Disjoint T U →
    ∀ x y : Vec m, OnSet T x → OnSet U y → |⟪F x, F y⟫| ≤ b * ‖x‖ * ‖y‖

def Delta (F : Vec m →ₗ[ℝ] Vec p) (s : ℕ) (d : ℝ) : Prop :=
  IsLeast {z : ℝ | RIP F s z} d

def Theta (F : Vec m →ₗ[ℝ] Vec p) (s t : ℕ) (b : ℝ) : Prop :=
  IsLeast {z : ℝ | ROP F s t z} b

theorem ripOrth {T U : Finset (Fin m)} (h : Disjoint T U)
    {x y : Vec m} (hx : OnSet T x) (hy : OnSet U y) : ⟪x, y⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ T
  · simp [hy j (Finset.disjoint_left.mp h hj)]
  · simp [hx j hj]

theorem ripPolar {F : Vec m →ₗ[ℝ] Vec p} {k : ℕ} {c : ℝ} (hc : RIP F k c)
    {T U : Finset (Fin m)} (hsize : (T ∪ U).card ≤ k) (hd : Disjoint T U)
    {x y : Vec m} (hx : OnSet T x) (hy : OnSet U y) (he : ‖x‖ = ‖y‖) :
    |⟪F x, F y⟫| ≤ c * ‖x‖ ^ 2 := by
  have hplus := hc.2 (x + y) ⟨T ∪ U, hsize, by
    intro j hj
    simp only [Finset.mem_union, not_or] at hj
    simp [hx j hj.1, hy j hj.2]⟩
  have hminus := hc.2 (x - y) ⟨T ∪ U, hsize, by
    intro j hj
    simp only [Finset.mem_union, not_or] at hj
    simp [hx j hj.1, hy j hj.2]⟩
  have h0 := ripOrth hd hx hy
  rw [map_add, norm_add_sq_real, norm_add_sq_real, h0, ← he] at hplus
  rw [map_sub, norm_sub_sq_real, norm_sub_sq_real, h0, ← he] at hminus
  exact abs_le.mpr ⟨by linarith only [hplus.1, hminus.2],
    by linarith only [hplus.2, hminus.1]⟩

theorem ripForward {F : Vec m →ₗ[ℝ] Vec p} {s t : ℕ} {c : ℝ}
    (hc : RIP F (s+t) c) : ROP F s t c := by
  refine ⟨hc.1, ?_⟩
  intro T U ht hu hdis x y hx hy
  by_cases x0 : x = 0
  · simp [x0]
  by_cases y0 : y = 0
  · simp [y0]
  have hx' : OnSet T (‖y‖ • x) := by
    intro j hj
    simp [hx j hj]
  have hy' : OnSet U (‖x‖ • y) := by
    intro j hj
    simp [hy j hj]
  have eq : ‖‖y‖ • x‖ = ‖‖x‖ • y‖ := by simp [norm_smul, mul_comm]
  have hcard := (Finset.card_union_le T U).trans (Nat.add_le_add ht hu)
  have hp := ripPolar hc hcard hdis hx' hy' eq
  rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
    abs_mul, abs_mul, abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)] at hp
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr y0) (norm_pos_iff.mpr x0))
  rw [mul_assoc]
  apply hp.trans_eq
  ring

theorem ripSplit {s t : ℕ} {z : Vec m} (hz : Sparse (s+t) z) :
    ∃ (T U : Finset (Fin m)) (x y : Vec m), T.card ≤ s ∧ U.card ≤ t ∧
      Disjoint T U ∧ OnSet T x ∧ OnSet U y ∧ z = x + y := by
  obtain ⟨V, hv, hvz⟩ := hz
  obtain ⟨T, ht, hc⟩ := Finset.exists_subset_card_eq (min_le_right s V.card)
  refine ⟨T, V \ T, cut T z, cut (V \ T) z, hc.le.trans (min_le_left _ _),
    ?_, Finset.disjoint_sdiff, ?_, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset ht, hc]
    omega
  · intro j hj
    exact ite_eq_right hj
  · intro j hj
    exact ite_eq_right hj
  · ext j
    by_cases hj : j ∈ T
    · simp [cut, hj]
    · by_cases hj' : j ∈ V
      · simp [cut, hj, hj']
      · simp [cut, hj, hj', hvz j hj']

theorem ripBackward {F : Vec m →ₗ[ℝ] Vec p} {s t : ℕ} {a b u : ℝ}
    (ha : RIP F s a) (hb : RIP F t b) (hu : ROP F s t u) :
    RIP F (s+t) (u + max a b) := by
  refine ⟨add_nonneg hu.1 (ha.1.trans (le_max_left _ _)), ?_⟩
  intro z hz
  obtain ⟨T, U, x, y, ht, hU, hd, hx, hy, rfl⟩ := ripSplit hz
  have px := ha.2 x ⟨T, ht, hx⟩
  have py := hb.2 y ⟨U, hU, hy⟩
  have hxy := abs_le.mp (hu.2 T U ht hU hd x y hx hy)
  have ax := mul_le_mul_of_nonneg_right (le_max_left a b) (sq_nonneg ‖x‖)
  have by' := mul_le_mul_of_nonneg_right (le_max_right a b) (sq_nonneg ‖y‖)
  have hcross := mul_nonneg hu.1 (sq_nonneg (‖x‖ - ‖y‖))
  rw [map_add, norm_add_sq_real, norm_add_sq_real, ripOrth hd hx hy]
  exact ⟨by linarith only [ax, by', hcross, px.1, py.1, hxy.1],
    by linarith only [ax, by', hcross, px.2, py.2, hxy.2]⟩

/-- Lemma 1.2. Restricted orthogonality and isometry constants. -/
def claim_1 : Prop :=
  ∀ (m p s t : ℕ) (F : Vec m →ₗ[ℝ] Vec p) (a b c u : ℝ),
    1 ≤ s → 1 ≤ t → s+t ≤ m →
    Delta F s a → Delta F t b → Delta F (s+t) c → Theta F s t u →
    u ≤ c ∧ c ≤ u + max a b

theorem prove_claim_1 : claim_1 := by
  intro m p s t F a b c u _ _ _ ha hb hc hu
  exact ⟨hu.2 (ripForward hc.1), hc.2 (ripBackward ha.1 hb.1 hu.1)⟩

theorem sparseInjective {s : ℕ} {F : Vec m →ₗ[ℝ] Vec p} {d : ℝ}
    (hd : RIP F s d) (h : d < 1) {x : Vec m} (hx : Sparse s x)
    (hz : F x = 0) : x = 0 := by
  have b := (hd.2 x hx).1
  rw [hz, norm_zero, sq, sq, mul_zero] at b
  by_contra hn
  have a : 0 < 1 - d := sub_pos.mpr h
  have k := norm_pos_iff.mpr hn
  exact (not_lt_of_ge b) (mul_pos a (mul_pos k k))

theorem sparseCoeffsUnique {s : ℕ} {F : Vec m →ₗ[ℝ] Vec p} {d : ℝ}
    (hd : RIP F (2*s) d) (h : d < 1) {x y : Vec m} (hx : Sparse s x)
    (hy : Sparse s y) (hz : F x = F y) : x = y := by
  obtain ⟨T,ht,xt⟩ := hx
  obtain ⟨U,hu,yu⟩ := hy
  apply sub_eq_zero.mp
  refine sparseInjective hd h ⟨T ∪ U, ?_, ?_⟩ (by rw [map_sub, hz, sub_self])
  · exact (Finset.card_union_le _ _).trans (by omega)
  · intro j hj
    simp only [Finset.mem_union, not_or] at hj
    simp [xt j hj.1, yu j hj.2]

theorem cutCoord (T : Finset (Fin m)) (x : Vec m) (j : Fin m) :
    cut T x j = if j ∈ T then x j else 0 := rfl

theorem cutOn (T : Finset (Fin m)) (x : Vec m) : OnSet T (cut T x) :=
  fun j h => by simp [cutCoord, h]

theorem lOnePos (x : Vec m) : 0 ≤ lOne x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem cutScaling (T : Finset (Fin m)) (x : Vec m) (a : ℝ) (ha : 0 < a) :
    lOne (a • x - cut T (a • x)) = a * lOne (x - cut T x) := by
  unfold lOne
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ T <;> simp [cutCoord, hj, abs_mul, abs_of_pos ha]

theorem cutTriangle (T : Finset (Fin m)) (x y : Vec m) :
    lOne (x + y - cut T (x + y)) ≤ lOne (x - cut T x) + lOne (y - cut T y) := by
  unfold lOne
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ∈ T
  · simp [cutCoord, hj]
  · simpa [cutCoord, hj] using abs_add_le (x j) (y j)

theorem innerCut {T : Finset (Fin m)} {c : Vec m} (hc : OnSet T c) (x : Vec m) :
    ⟪c, x⟫ = ⟪c, cut T x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ T
  · simp [cutCoord, hj]
  · simp [hc j hj]

theorem reprOnRange (F : Vec m →ₗ[ℝ] Vec p) (l : Vec m →ₗ[ℝ] ℝ)
    (h : ∀ x, F x = 0 → l x = 0) :
    ∃ w ∈ LinearMap.range F, ∀ x, ⟪w, F x⟫ = l x := by
  have hk : LinearMap.ker F.rangeRestrict ≤ LinearMap.ker l := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply h
    exact congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  have hs := LinearMap.range_eq_top.mp F.range_rangeRestrict
  let a : LinearMap.range F →ₗ[ℝ] ℝ := LinearMap.liftOfSurjective hs ⟨l, hk⟩
  let w := (InnerProductSpace.toDual ℝ (LinearMap.range F)).symm a.toContinuousLinearMap
  refine ⟨w.val, w.property, fun x => ?_⟩
  change ⟪w, F.rangeRestrict x⟫ = l x
  unfold w
  rw [InnerProductSpace.toDual_symm_apply]
  exact LinearMap.equivOfSurjective_apply hs hk

theorem dualFromKernel (F : Vec m →ₗ[ℝ] Vec p) (T : Finset (Fin m)) (c : Vec m)
    (hc : OnSet T c) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ x : Vec m, F x = 0 → ⟪c, x⟫ ≤ B * lOne (x - cut T x)) :
    ∃ w ∈ LinearMap.range F, (∀ j ∈ T, ⟪w, column F j⟫ = c j) ∧
      ∀ j ∉ T, |⟪w, column F j⟫| ≤ B := by
  let N : Vec m → ℝ := fun x => B * lOne (x - cut T x)
  have nh : ∀ a : ℝ, 0 < a → ∀ x, N (a • x) = a * N x := by
    intro a ha x
    unfold N
    rw [cutScaling T x a ha, mul_left_comm]
  have nt : ∀ x y, N (x+y) ≤ N x + N y := by
    intro x y
    unfold N
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (cutTriangle T x y) hb
  obtain ⟨g, hg, hle⟩ := exists_extension_of_le_sublinear
    ((innerₗ (Vec m) c).toPMap (LinearMap.ker F)) N nh nt (fun x => h x.val x.property)
  obtain ⟨w,hw,hwg⟩ := reprOnRange F (innerₗ (Vec m) c - g) (by
    intro x hx
    apply sub_eq_zero.mpr
    exact (hg ⟨x,hx⟩).symm)
  have hAbs (x : Vec m) : |g x| ≤ N x := by
    have hl := hle (-x)
    rw [map_neg, show N (-x) = N x by
      unfold N lOne
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ T <;> simp [cutCoord, hj]] at hl
    exact abs_le.mpr ⟨neg_le.mp hl, hle x⟩
  have hEval (j : Fin m) :
      ⟪w, column F j⟫ = c j - g (EuclideanSpace.single j 1) := by
    rw [column, hwg, LinearMap.sub_apply]
    change ⟪c, EuclideanSpace.single j (1:ℝ)⟫ - _ = _
    simp [EuclideanSpace.inner_single_right]
  have hSingle (j : Fin m) :
      N (EuclideanSpace.single j 1) = if j ∈ T then 0 else B := by
    have he : lOne ((EuclideanSpace.single j 1 : Vec m) - cut T (EuclideanSpace.single j 1)) =
        if j ∈ T then 0 else 1 := by
      unfold lOne
      rw [Finset.sum_eq_single j]
      · by_cases hj : j ∈ T <;> simp [cutCoord, hj]
      · intro i _ hne
        simp [cutCoord, hne]
      · simp
    unfold N
    rw [he]
    split <;> simp
  refine ⟨w,hw,fun j hj => ?_,fun j hj => ?_⟩
  · have h0 := hAbs (EuclideanSpace.single j 1)
    rw [hSingle, ite_eq_left hj] at h0
    rw [hEval, abs_nonpos_iff.mp h0, sub_zero]
  · have h0 := hAbs (EuclideanSpace.single j 1)
    rw [hSingle, ite_eq_right hj] at h0
    rw [hEval, hc j hj, zero_sub, abs_neg]
    exact h0

theorem blkFirst (x : Vec m) (s : ℕ) (X : Finset (Fin m)) (hs : s ≤ X.card) :
    ∃ U : Finset (Fin m), U ⊆ X ∧ U.card = s ∧
      ∀ j ∈ X \ U, ∀ i ∈ U, |x j| ≤ |x i| := by
  induction s generalizing X with
  | zero => exact ⟨∅, empty_subset _, card_empty, fun _ _ _ hi => False.elim (notMem_empty _ hi)⟩
  | succ k ih =>
    obtain ⟨a, ha, hmax⟩ := exists_max_image X (fun i => |x i|)
      (card_pos.mp (by omega))
    have hk : k ≤ (X.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨V, hv, hvc, hvt⟩ := ih (X.erase a) hk
    have hn : a ∉ V := fun h => notMem_erase a X (hv h)
    refine ⟨insert a V, insert_subset ha (hv.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_notMem hn, hvc]
    · intro j hj i hi
      obtain ⟨hjX,hj⟩ := mem_sdiff.mp hj
      rw [mem_insert, not_or] at hj
      rcases mem_insert.mp hi with rfl|hi
      · exact hmax _ hjX
      · exact hvt j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hj.1,hjX⟩,hj.2⟩) i hi

theorem blkNorm {s : ℕ} (hs : 0 < s) (x : Vec m) (U V : Finset (Fin m))
    (hu : U.card = s) (hv : V.card ≤ s) (h : ∀ j ∈ V, ∀ i ∈ U, |x j| ≤ |x i|) :
    ‖cut V x‖ ≤ (∑ i ∈ U, |x i|) / Real.sqrt s := by
  let A := ∑ i ∈ U, |x i|
  have hp : 0 ≤ A := sum_nonneg (fun _ _ => abs_nonneg _)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hh (j : Fin m) (hj : j ∈ V) : |x j| ≤ A / s := by
    rw [le_div_iff₀ hs', mul_comm]
    have hsum := sum_le_sum (s := U) (fun i hi => h j hj i hi)
    simpa [hu, A] using hsum
  have he : ‖cut V x‖ ^ 2 = ∑ i ∈ V, (x i)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have eq (i : Fin m) : (cut V x i)^2 = if i ∈ V then (x i)^2 else 0 := by
      by_cases h' : i ∈ V <;> simp [cut,h']
    simp_rw [eq]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg hp (Real.sqrt_nonneg _))).mp
  rw [he]
  calc
    _ ≤ ∑ _i ∈ V, (A / s)^2 := by
      apply sum_le_sum
      intro i hi
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hh i hi) 2
    _ = V.card * (A / s)^2 := by simp
    _ ≤ s * (A / s)^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (sq_nonneg _)
    _ = (A / Real.sqrt s)^2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hs'.le]
      field_simp

theorem blkSumCut (x : Vec m) {X V : Finset (Fin m)} (hV : V ⊆ X) :
    cut X x = cut V x + cut (X \ V) x := by
  ext j
  by_cases hj : j ∈ V
  · simp [cut,hj,hV hj]
  · simp [cut,hj]

theorem blkRecursive {s : ℕ} (hs : 0 < s) (x : Vec m) (X : Finset (Fin m)) :
    ∃ U : Finset (Fin m), U ⊆ X ∧ U.card ≤ s ∧
      ∀ (f : Vec m →ₗ[ℝ] ℝ) (b : ℝ), 0 ≤ b →
      (∀ W : Finset (Fin m), W.card ≤ s → W ⊆ X \ U →
        ∀ z : Vec m, OnSet W z → |f z| ≤ b * ‖z‖) →
      |f (cut (X \ U) x)| ≤ b * ((∑ i ∈ X, |x i|) / Real.sqrt s) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases h : s ≤ X.card
    · obtain ⟨U,hu,huc,htop⟩ := blkFirst x s X h
      have hne : U.Nonempty := card_pos.mp (huc.symm ▸ hs)
      obtain ⟨V,hv,hvc,hrec⟩ := ih (X \ U) (sdiff_ssubset hu hne)
      refine ⟨U,hu,huc.le,fun f b hb hbnd => ?_⟩
      have h1 : |f (cut V x)| ≤ b * ((∑ i ∈ U, |x i|) / Real.sqrt s) := by
        have hv' : OnSet V (cut V x) := fun j hj => by simp [cut,hj]
        exact (hbnd V hvc hv _ hv').trans (mul_le_mul_of_nonneg_left
          (blkNorm hs x U V huc hvc (fun j hj => htop j (hv hj))) hb)
      have h2 := hrec f b hb (fun W hw hwsub => hbnd W hw (hwsub.trans sdiff_subset))
      rw [blkSumCut x hv, map_add]
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      rw [← mul_add, ← add_div, add_comm (∑ i ∈ U, |x i|), sum_sdiff hu]
    · refine ⟨X,Subset.rfl,le_of_not_ge h,fun f b hb _ => ?_⟩
      have he : cut (X \ X) x = 0 := by ext i; simp [cut]
      rw [he, map_zero, abs_zero]
      exact mul_nonneg hb (div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (Real.sqrt_nonneg _))

theorem tailBlocks {s : ℕ} (hs : 0 < s) (T : Finset (Fin m)) (x : Vec m) :
    ∃ U : Finset (Fin m), U.card ≤ s ∧ Disjoint T U ∧
    ∀ (f : Vec m →ₗ[ℝ] ℝ) (b : ℝ), 0 ≤ b →
    (∀ W : Finset (Fin m), W.card ≤ s → Disjoint (T ∪ U) W →
      ∀ z : Vec m, OnSet W z → |f z| ≤ b * ‖z‖) →
    |f (x - cut T x - cut U x)| ≤ b * (lOne (x - cut T x) / Real.sqrt s) := by
  obtain ⟨U,hu,huc,hblk⟩ := blkRecursive hs x (univ \ T)
  have hd : Disjoint T U := Finset.disjoint_left.mpr (fun _ ht hj =>
    (mem_sdiff.mp (hu hj)).2 ht)
  refine ⟨U,huc,hd,fun f b hb hbnd => ?_⟩
  have h1 : x - cut T x = cut (univ \ T) x := by
    ext i
    by_cases hi : i ∈ T <;> simp [cut,hi]
  have h2 : x - cut T x - cut U x = cut ((univ \ T) \ U) x := by
    rw [h1, blkSumCut x hu, add_sub_cancel_left]
  have h3 : lOne (x - cut T x) = ∑ i ∈ univ \ T, |x i| := by
    rw [h1]
    unfold lOne
    have eq (i : Fin m) : |cut (univ \ T) x i| = if i ∈ univ \ T then |x i| else 0 := by
      by_cases hi : i ∈ T <;> simp [cut,hi]
    simp_rw [eq]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h2,h3]
  refine hblk f b hb fun W hw hsub => hbnd W hw ?_
  apply Finset.disjoint_left.mpr
  intro j hj hwj
  obtain ⟨hjt,hju⟩ := mem_sdiff.mp (hsub hwj)
  exact (mem_union.mp hj).elim (mem_sdiff.mp hjt).2 hju

theorem separatedBound {F : Vec m →ₗ[ℝ] Vec p} {s : ℕ} {d b R : ℝ}
    (hd : RIP F s d) (hb : ROP F s s b) (hR : 0 ≤ R)
    {T U : Finset (Fin m)} (ht : T.card ≤ s) (hu : U.card ≤ s) (htu : Disjoint T U)
    {x y z : Vec m} (hx : OnSet T x) (hy : OnSet U y)
    (hz : F x + F y + F z = 0) (tail : |⟪F x, F z⟫| ≤ b * ‖x‖ * R) :
    (1 - d) * ‖x‖ ≤ b * (‖y‖ + R) := by
  have hb0 := hb.1
  by_cases h : x = 0
  · rw [h, norm_zero, mul_zero]
    exact mul_nonneg hb0 (add_nonneg (norm_nonneg _) hR)
  have h1 := (hd.2 x ⟨T,ht,hx⟩).1
  have h2 := (abs_le.mp (hb.2 T U ht hu htu x y hx hy)).1
  have h3 := (abs_le.mp tail).1
  have he := congrArg (fun v => ⟪F x, v⟫) hz
  simp only [inner_add_right, inner_zero_right, real_inner_self_eq_norm_sq] at he
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  linarith only [h1,h2,h3,he]

theorem maxBound {a b d r u v : ℝ} (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hba : b ≤ a) (h : d + a < 1)
    (huv : (1-d)*u ≤ b*(v+r)) (hvu : (1-d)*v ≤ b*(u+r)) :
    u ≤ b*r / (1-d-a) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-d-a)).mpr
  rcases le_total v u with h'|h'
  · linarith only [huv, mul_le_mul_of_nonneg_left h' hb, mul_le_mul_of_nonneg_right hba hu]
  · have H : v * (1-d-a) ≤ b*r := by
      linarith only [hvu, mul_le_mul_of_nonneg_left h' hb, mul_le_mul_of_nonneg_right hba hv]
    exact (mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 1-d-a)).trans H

theorem kernelCut {F : Vec m →ₗ[ℝ] Vec p} {s : ℕ} {d b a : ℝ}
    (hs : 0 < s) (hd : RIP F s d) (hb : Theta F s s b) (ha : Theta F s (2*s) a)
    (h : d + a < 1) {T : Finset (Fin m)} (ht : T.card ≤ s) (x : Vec m) (hx : F x = 0) :
    ‖cut T x‖ ≤ b * (lOne (x - cut T x) / Real.sqrt s) / (1-d-a) := by
  have hba : b ≤ a := by
    apply hb.2
    exact ⟨ha.1.1, fun W V hw hv => ha.1.2 W V hw (by omega)⟩
  obtain ⟨U,hu,htu,htail⟩ := tailBlocks hs T x
  let z := x - cut T x - cut U x
  let R := lOne (x - cut T x) / Real.sqrt s
  have hr : 0 ≤ R := div_nonneg (lOnePos _) (Real.sqrt_nonneg _)
  have he : F (cut T x) + F (cut U x) + F z = 0 := by
    unfold z
    rw [map_sub, map_sub, hx]
    abel
  have tail (V : Finset (Fin m)) (hv : V.card ≤ s) (hV : V ⊆ T ∪ U) :
      |⟪F (cut V x), F z⟫| ≤ b * ‖cut V x‖ * R := by

    refine htail ((innerₗ (Vec p) (F (cut V x))).comp F) (b * ‖cut V x‖)
      (mul_nonneg hb.1.1 (norm_nonneg _)) ?_
    intro W hw hdw y hy
    exact hb.1.2 V W hv hw (Disjoint.mono_left hV hdw) _ _ (cutOn V x) hy
  refine maxBound hb.1.1 (norm_nonneg (cut T x)) (norm_nonneg (cut U x)) hba h ?_ ?_
  · exact separatedBound hd hb.1 hr ht hu htu (cutOn T x) (cutOn U x) he
      (tail T ht Finset.subset_union_left)
  · rw [add_comm (F (cut T x))] at he
    exact separatedBound hd hb.1 hr hu ht htu.symm (cutOn U x) (cutOn T x) he
      (tail U hu Finset.subset_union_right)

/-- Lemma 2.2. A dual vector in the span of the columns. -/
def claim_6 : Prop :=
  ∀ (m p s : ℕ) (F : Vec m →ₗ[ℝ] Vec p) (d b a : ℝ),
    1 ≤ s → 3*s ≤ m → Delta F s d → Theta F s s b → Theta F s (2*s) a →
    d + a < 1 → ∀ (T : Finset (Fin m)) (c : Vec m), T.card ≤ s → OnSet T c →
    ∃ w ∈ LinearMap.range F, (∀ j ∈ T, ⟪w, column F j⟫ = c j) ∧
      ∀ j ∉ T, |⟪w, column F j⟫| ≤ b / ((1-d-a) * Real.sqrt s) * ‖c‖

theorem prove_claim_6 : claim_6 := by
  intro m p s F d b a hs _ hd hb ha h T c ht hc
  have hb0 := hb.1.1
  have h0 : 0 < 1-d-a := by linarith
  apply dualFromKernel F T c hc _ (by positivity)
  intro x hx
  rw [innerCut hc]
  calc
    _ ≤ ‖c‖ * ‖cut T x‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (kernelCut hs hd.1 hb ha h ht x hx) (norm_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

noncomputable def signVec (x : Vec m) : Vec m :=
  WithLp.toLp 2 (fun j => if x j = 0 then 0 else if 0 < x j then 1 else -1)

theorem signEval (x : Vec m) (j : Fin m) :
    x j * signVec x j = |x j| ∧ |signVec x j| ≤ 1 := by
  change x j * (if x j = 0 then (0:ℝ) else if 0 < x j then 1 else -1) = |x j| ∧
    |if x j = 0 then (0:ℝ) else if 0 < x j then 1 else -1| ≤ 1
  rcases lt_trichotomy (x j) 0 with h|h|h
  · simp [h.ne, not_lt.mpr h.le, abs_of_neg h]
  · simp [h]
  · simp [h.ne', h, abs_of_pos h]

theorem signSupport {T : Finset (Fin m)} {x : Vec m} (hx : OnSet T x) : OnSet T (signVec x) := by
  intro j hj
  simp [signVec, hx j hj]

theorem signSize {T : Finset (Fin m)} {x : Vec m} {s : ℕ} (ht : T.card ≤ s)
    (hx : OnSet T x) : ‖signVec x‖ ≤ Real.sqrt s := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ j ∈ T, (signVec x j)^2 := by
      refine (Finset.sum_subset (Finset.subset_univ T) ?_).symm
      intro i _ hi
      rw [signSupport hx i hi]
      norm_num
    _ ≤ ∑ _j ∈ T, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have h := abs_le.mp (signEval x i).2
      nlinarith [h.1, h.2]
    _ = T.card := by simp
    _ ≤ _ := by exact_mod_cast ht

theorem expandDual (F : Vec m →ₗ[ℝ] Vec p) (w : Vec p) (x : Vec m) :
    ⟪w,F x⟫ = ∑ j, x j * ⟪w,column F j⟫ := by
  have q : ∑ j, x j • EuclideanSpace.single j (1:ℝ) = x := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x
  conv_lhs => rw [← q]
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, column]

theorem dualUnique {s : ℕ} {F : Vec m →ₗ[ℝ] Vec p} {d : ℝ}
    (hd : RIP F s d) (h : d < 1) (T : Finset (Fin m)) (ht : T.card ≤ s)
    (c : Vec m) (hc : OnSet T c) (w : Vec p)
    (hin : ∀ j ∈ T, ⟪w, column F j⟫ = signVec c j)
    (hout : ∀ j ∉ T, |⟪w, column F j⟫| < 1)
    (y : Vec m) (hy : F y = F c) (hle : lOne y ≤ lOne c) : y = c := by
  have hc' : ⟪w, F c⟫ = lOne c := by
    rw [expandDual, lOne]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T
    · rw [hin i hi]
      exact (signEval c i).1
    · simp [hc i hi]
  have lb (i : Fin m) (_hi : i ∈ univ) : y i * ⟪w,column F i⟫ ≤ |y i| := by
    have hb : |⟪w,column F i⟫| ≤ 1 := by
      by_cases hi : i ∈ T
      · rw [hin i hi]
        exact (signEval c i).2
      · exact (hout i hi).le
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hb
  have he : ∑ i, y i * ⟪w,column F i⟫ = ∑ i, |y i| := by
    refine le_antisymm (Finset.sum_le_sum lb) ?_
    rw [← expandDual, hy, hc']
    exact hle
  have hyT : OnSet T y := by
    intro i hi
    by_contra hn
    have hl := mul_lt_of_lt_one_right (abs_pos.mpr hn) (hout i hi)
    rw [← abs_mul, (Finset.sum_eq_sum_iff_of_le lb).mp he i (mem_univ i), abs_abs] at hl
    exact lt_irrefl _ hl
  apply sub_eq_zero.mp
  apply sparseInjective hd h _ (by rw [map_sub, hy, sub_self])
  exact ⟨T,ht,fun i hi => by simp [hyT i hi,hc i hi]⟩

def UniqueBasisPursuit (F : Vec m →ₗ[ℝ] Vec p) (c : Vec m) : Prop :=
  ∀ y : Vec m, F y = F c → y ≠ c → lOne c < lOne y

/-- Theorem 1.4. Exact sparse recovery by basis pursuit. -/
def claim_3 : Prop :=
  ∀ (m p s : ℕ) (F : Vec m →ₗ[ℝ] Vec p) (d b a : ℝ),
    1 ≤ s → 3*s ≤ m → Delta F s d → Theta F s s b → Theta F s (2*s) a →
    d + b + a < 1 → ∀ c : Vec m, Sparse s c → UniqueBasisPursuit F c

theorem prove_claim_3 : claim_3 := by
  intro m p s F d b a hs hm hd hb ha h c hc y hy hne
  obtain ⟨T,ht,hc⟩ := hc
  have hb0 := hb.1.1
  have ha0 := ha.1.1
  have hpos : 0 < 1-d-a := by linarith
  have hs' : 0 < Real.sqrt s := by positivity
  obtain ⟨w,_,hin,hout⟩ := prove_claim_6 m p s F d b a hs hm hd hb ha
    (by linarith) T (signVec c) ht (signSupport hc)
  have hstrict (j : Fin m) (hj : j ∉ T) : |⟪w, column F j⟫| < 1 := by
    refine (hout j hj).trans_lt ?_
    calc
      _ ≤ b / ((1-d-a) * Real.sqrt s) * Real.sqrt s :=
        mul_le_mul_of_nonneg_left (signSize ht hc) (by positivity)
      _ = b / (1-d-a) := by field_simp
      _ < 1 := (div_lt_one hpos).mpr (by linarith)
  by_contra! hle
  exact hne (dualUnique hd.1 (by linarith) T ht c hc w hin hstrict y hy hle)

/-- Theorem 1.5. The coding map has full column rank as specified in 1.1. -/
def claim_4 : Prop :=
  ∀ (m n p s : ℕ) (A : Vec n →ₗ[ℝ] Vec m) (F : Vec m →ₗ[ℝ] Vec p) (d b a : ℝ),
    n < m → Function.Injective A → F.comp A = 0 →
    1 ≤ s → 3*s ≤ m → Delta F s d → Theta F s s b → Theta F s (2*s) a →
    d + b + a < 1 → ∀ (f : Vec n) (e : Vec m), Sparse s e →
    let y := A f + e
    ∀ g : Vec n, g ≠ f → lOne (y - A f) < lOne (y - A g)

theorem prove_claim_4 : claim_4 := by
  intro m n p s A F d b a _ hi hFA hs hm hd hb ha h f e he y g hgf
  have hz (x : Vec n) : F (A x) = 0 := by
    change F.comp A x = 0
    rw [hFA]
    rfl
  have eq : y - A f = e := by unfold y; abel
  rw [eq]
  apply prove_claim_3 m p s F d b a hs hm hd hb ha h e he
  · unfold y
    rw [map_sub, map_add, hz, hz, zero_add, sub_zero]
  · intro h'
    apply hgf
    apply hi
    exact sub_right_inj.mp (h'.trans eq.symm)

/-- Lemma 2.1 as printed, retaining the two different orthogonality constants. -/
def claim_5 : Prop :=
  ∃ K : ℝ → ℝ, ∀ (m p s t : ℕ) (F : Vec m →ₗ[ℝ] Vec p) (d a b : ℝ),
    1 ≤ s → 1 ≤ t → 2*s ≤ m → s+t ≤ m →
    Delta F s d → Theta F s s a → Theta F s t b → d < 1 →
    0 < K d ∧ ∀ (T : Finset (Fin m)) (c : Vec m), T.card ≤ s → OnSet T c →
      ∃ w ∈ LinearMap.range F, (∀ j ∈ T, ⟪w, column F j⟫ = c j) ∧
        ‖w‖ ≤ K d * ‖c‖ ∧
        ∃ E : Finset (Fin m), Disjoint T E ∧ E.card ≤ t ∧
          (∀ j ∉ T ∪ E, |⟪w, column F j⟫| ≤ b / ((1-d) * Real.sqrt t) * ‖c‖) ∧
          Real.sqrt (∑ j ∈ E, |⟪w, column F j⟫|^2) ≤ a / (1-d) * ‖c‖

noncomputable def excepF : Vec 4 →ₗ[ℝ] Vec 2 where
  toFun x := WithLp.toLp 2 ![x 0 + x 1 + x 2, x 3]
  map_add' x y := by
    ext j
    fin_cases j <;> simp; ring
  map_smul' r x := by
    ext j
    fin_cases j <;> simp; ring

theorem excepSingle (j : Fin 4) (r : ℝ) :
    excepF (EuclideanSpace.single j r) =
      EuclideanSpace.single (if j = 3 then (1 : Fin 2) else 0) r := by
  ext k
  fin_cases j <;> fin_cases k <;> norm_num [excepF, PiLp.single_apply]

theorem excepOnOne {T : Finset (Fin 4)} {x : Vec 4} {j : Fin 4}
    (ht : T ⊆ {j}) (hx : OnSet T x) : x = EuclideanSpace.single j (x j) := by
  ext k
  by_cases h : k = j
  · subst k; simp
  · have hn : k ∉ T := fun hk => h (mem_singleton.mp (ht hk))
    simp [h, hx k hn]

theorem excepIsom {x : Vec 4} (hx : Sparse 1 x) : ‖excepF x‖ = ‖x‖ := by
  obtain ⟨T, ht, h⟩ := hx
  obtain ⟨j,hj⟩ := card_le_one_iff_subset_singleton.mp ht
  rw [excepOnOne hj h, excepSingle]
  simp

theorem excepDelta : Delta excepF 1 0 := by
  refine ⟨⟨le_rfl, fun x hx => ?_⟩, fun _ h => h.1⟩
  simp [excepIsom hx]

theorem excepUnit {j : Fin 4} : OnSet {j} (EuclideanSpace.single j 1) := by
  intro k hk
  have h := mt mem_singleton.mpr hk
  simp [h]

theorem excepThetaOne : Theta excepF 1 1 1 := by
  refine ⟨⟨zero_le_one, ?_⟩, ?_⟩
  · intro T U ht hu _ x y hx hy
    have i := excepIsom (x := x) ⟨T,ht,hx⟩
    have j := excepIsom (x := y) ⟨U,hu,hy⟩
    simpa only [i, j, one_mul] using abs_real_inner_le_norm (excepF x) (excepF y)
  · intro b hb
    have h := hb.2 {0} {1} (by simp) (by simp) (by decide) _ _ excepUnit excepUnit
    simpa [excepSingle, EuclideanSpace.inner_single_left] using h

theorem excepProj (j : Fin 4) (y : Vec 4) (hy : y j = 0) :
    |excepF y (if j = 3 then 1 else 0)| ≤ Real.sqrt 2 * ‖y‖ := by
  have hn : 0 ≤ Real.sqrt 2 * ‖y‖ := by positivity
  apply le_of_sq_le_sq _ hn
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]
  fin_cases j <;> norm_num [excepF] at hy ⊢
  · change y 0 = 0 at hy
    rw [hy]
    nlinarith [sq_nonneg (y 1 - y 2), sq_nonneg (y 3)]
  · change y 1 = 0 at hy
    rw [hy]
    nlinarith [sq_nonneg (y 0 - y 2), sq_nonneg (y 3)]
  · change y 2 = 0 at hy
    rw [hy]
    nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 3)]
  · change y 3 = 0 at hy
    rw [hy]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]

theorem excepThetaThree : Theta excepF 1 3 (Real.sqrt 2) := by
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · intro T U ht _ h x y hx hy
    obtain ⟨j, hj⟩ := card_le_one_iff_subset_singleton.mp ht
    rw [excepOnOne hj hx, excepSingle]
    by_cases hm : j ∈ T
    · have hyj := hy j (Finset.disjoint_left.mp h hm)
      have i := mul_le_mul_of_nonneg_left (excepProj j y hyj) (abs_nonneg (x j))
      rw [EuclideanSpace.inner_single_left, abs_mul]
      simpa [mul_assoc, mul_left_comm, mul_comm] using i
    · simp [hx j hm, EuclideanSpace.inner_single_left]
  · intro b hb
    let y : Vec 4 := WithLp.toLp 2 ![0, 1, 1, 0]
    have hy : OnSet {1,2} y := by
      intro i hi
      fin_cases i <;> first | rfl | norm_num at hi
    have yn : ‖y‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg y)]
      norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, y]
    have h := hb.2 {0} {1,2} (by simp) (by decide) (by decide) _ y excepUnit hy
    rw [excepSingle, yn, EuclideanSpace.inner_single_left] at h
    norm_num [excepF, y] at h
    apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.sqrt 2)
    rw [Real.mul_self_sqrt (by norm_num)]
    exact h


theorem refute_claim_5 : ¬ claim_5 := by
  rintro ⟨K,h⟩
  have hi := h 4 2 1 3 excepF 0 1 (Real.sqrt 2) (by decide) (by decide)
    (by decide) (by decide) excepDelta excepThetaOne excepThetaThree zero_lt_one
  obtain ⟨w,_,hw,_,E,_,_,he,hb⟩ := hi.2 {0} (EuclideanSpace.single 0 1) (by simp) excepUnit
  have hv : ⟪w, (EuclideanSpace.single 0 1 : Vec 2)⟫ = 1 := by
    simpa [column, excepSingle] using hw 0 (by simp)
  have lt : Real.sqrt 2 / Real.sqrt 3 < 1 := by
    apply (div_lt_one (by positivity : 0 < Real.sqrt 3)).mpr
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hm : ({1,2} : Finset (Fin 4)) ⊆ E := by
    intro j hj
    by_contra hn
    have h0 : j ≠ 0 := by
      intro heq
      subst j
      norm_num at hj
    have h3 : j ≠ 3 := by
      intro heq
      subst j
      norm_num at hj
    have he' := he j (by simp [h0, hn])
    apply lt.not_ge
    simpa [column, excepSingle, h3, hv] using he'
  have sumle := Finset.sum_le_sum_of_subset_of_nonneg (f :=
    fun j => |⟪w, column excepF j⟫|^2) hm (fun _ _ _ => sq_nonneg _)
  have eq : (∑ j ∈ ({1,2} : Finset (Fin 4)), |⟪w, column excepF j⟫|^2) = 2 := by
    norm_num [column, excepSingle, hv]
  rw [eq] at sumle
  have hsq : Real.sqrt 2 ≤ 1 := by
    apply (Real.sqrt_le_sqrt sumle).trans
    simpa using hb
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

noncomputable def gaussEntries (p m : ℕ) : MeasureTheory.Measure (Fin p × Fin m → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin p × Fin m =>
    ProbabilityTheory.gaussianReal 0 (Real.toNNReal (1 / (p : ℝ))))

noncomputable def gaussMap (a : Fin p × Fin m → ℝ) : Vec m →ₗ[ℝ] Vec p :=
  Matrix.toEuclideanLin (Matrix.of fun i j => a (i, j))

noncomputable def gaussEntropy (r : ℝ) : ℝ :=
  -r * Real.log r - (1 - r) * Real.log (1 - r)

noncomputable def gaussDeviation (p m : ℕ) (r : ℝ) : ℝ :=
  Real.sqrt ((m : ℝ) / p) * (Real.sqrt r + Real.sqrt (2 * gaussEntropy r))

/-- Lemma 3.1. Failure of the RIP inequalities at d is precisely δ_S > d. -/
def claim_7 : Prop :=
  ∀ (m p s : ℕ) (ε : ℝ), 1 ≤ p → 1 ≤ s → s < m → 0 < ε →
    let r := (s : ℝ) / m
    (gaussEntries p m).real
      {a | ¬ RIP (gaussMap a) s ((1 + (1 + ε) * gaussDeviation p m r)^2 - 1)} ≤
    2 * Real.exp (-(m : ℝ) * gaussEntropy r * ε / 2)

noncomputable def grp {N : ℕ} (i : Fin N) (j : Fin 4) : Fin (N*4+1) :=
  (finProdFinEquiv (i,j)).succ

def Compressible (s B : ℝ) (x : Vec m) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), Antitone (fun j => |x (σ j)|) ∧
    ∀ j : Fin m, |x (σ j)| ≤ B * ((j.val + 1 : ℝ) ^ (-s))

def OptimalL1 (F : Vec m →ₗ[ℝ] Vec p) (x z : Vec m) : Prop :=
  F z = F x ∧ ∀ y, F y = F x → lOne z ≤ lOne y

def FamSpec (N : ℕ) (F : Vec (N*4+1) →ₗ[ℝ] Vec (N*3+1)) : Prop :=
  (∀ j, 79 / 100 ≤ ‖column F j‖^2 ∧ ‖column F j‖^2 ≤ 1) ∧
  (∀ i j, i ≠ j → |⟪column F i,column F j⟫| ≤ 21 / 100) ∧
  column F 0 = EuclideanSpace.single 0 1 ∧
  (∀ i : Fin N, ∑ j : Fin 4, column F (grp i j) = (4 / 5 : ℝ) • column F 0) ∧
  ∀ (i : Fin N) (j k : Fin 4), ⟪column F (grp i j),column F (grp i k)⟫ =
    if j = k then 79/100 else -21/100

noncomputable def famMatSigns : Fin 4 → Fin 3 → ℝ :=
  ![![1/2,1/2,1/2], ![1/2,-1/2,-1/2], ![-1/2,1/2,-1/2], ![-1/2,-1/2,1/2]]

theorem famMatSignsProd (j l : Fin 4) :
    (∑ k, famMatSigns l k * famMatSigns j k) = if j = l then 3/4 else -1/4 := by
  fin_cases j <;> fin_cases l <;> norm_num [Fin.sum_univ_succ, famMatSigns]

noncomputable def famMatBlock {N : ℕ} (i : Fin N) (j : Fin 4) : Vec (N*3+1) :=
  WithLp.toLp 2 (Fin.cases (1/5) (fun r =>
    if (finProdFinEquiv.symm r).1 = i then famMatSigns j (finProdFinEquiv.symm r).2 else 0))

theorem famMatBlockProd {N : ℕ} (i k : Fin N) (j l : Fin 4) :
    ⟪famMatBlock i j, famMatBlock k l⟫ =
      1/25 + if i = k then (if j = l then 3/4 else -1/4) else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
    ← Equiv.sum_comp (finProdFinEquiv : Fin N × Fin 3 ≃ _), Fintype.sum_prod_type]
  simp only [famMatBlock, WithLp.ofLp_toLp, Pi.star_apply, star_trivial,
    Fin.cases_zero, Fin.cases_succ, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hik : i = k <;> simp [hik, famMatSignsProd] <;> ring
  · intro a _ ha
    simp [ha]
  · simp

noncomputable def famMatVec (N : ℕ) : Fin (N*4+1) → Vec (N*3+1) :=
  Fin.cases (EuclideanSpace.single 0 1) (fun r =>
    famMatBlock (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)

theorem famMatGroup {N : ℕ} (i : Fin N) (j : Fin 4) :
    famMatVec N (grp i j) = famMatBlock i j := by
  simp only [famMatVec, grp, Fin.cases_succ, Equiv.symm_apply_apply]

theorem famMatCases {N : ℕ} {P : Fin (N*4+1) → Prop}
    (h0 : P 0) (h1 : ∀ i j, P (grp i j)) : ∀ x, P x := by
  refine Fin.cases h0 fun x => ?_
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin N × Fin 4 ≃ _).surjective x
  exact h1 i j

theorem famMatSum {N : ℕ} (i : Fin N) :
    ∑ j, famMatBlock i j = (4/5 : ℝ) • EuclideanSpace.single 0 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  ext r
  refine Fin.cases ?_ (fun a => ?_) r
  · norm_num [famMatBlock]
  · obtain ⟨⟨k,l⟩,rfl⟩ := (finProdFinEquiv : Fin N × Fin 3 ≃ _).surjective a
    simp only [PiLp.add_apply, famMatBlock, Fin.cases_succ, Equiv.symm_apply_apply]
    by_cases h : k = i
    · fin_cases l <;> norm_num [h, famMatSigns]
    · simp [h]

theorem famMatVecProd {N : ℕ} :
    ∀ a b, a ≠ b → |⟪famMatVec N a, famMatVec N b⟫| ≤ 21/100 := by
  refine famMatCases ?_ ?_
  · refine famMatCases (fun h => (h rfl).elim) ?_
    intro i j _
    rw [famMatGroup]
    norm_num [famMatVec, famMatBlock, EuclideanSpace.inner_single_left]
  · intro i j
    refine famMatCases ?_ ?_
    · intro _
      rw [famMatGroup]
      norm_num [famMatVec, famMatBlock, EuclideanSpace.inner_single_right]
    · intro k l h
      rw [famMatGroup, famMatGroup, famMatBlockProd]
      by_cases hik : i = k
      · subst k
        have hjl : j ≠ l := by intro eq; subst l; exact h rfl
        norm_num [hjl]
      · norm_num [hik]

theorem famExists (N : ℕ) :
    ∃ F : Vec (N*4+1) →ₗ[ℝ] Vec (N*3+1), FamSpec N F := by
  let b := (EuclideanSpace.basisFun (Fin (N*4+1)) ℝ).toBasis
  let F := b.constr ℝ (famMatVec N)
  have hc (j) : column F j = famMatVec N j := by
    simpa only [column, F, b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      using b.constr_basis ℝ (famMatVec N) j
  refine ⟨F, ?_⟩
  unfold FamSpec
  simp only [hc]
  refine ⟨famMatCases ?_ ?_, famMatVecProd, rfl, ?_, ?_⟩
  · norm_num [famMatVec]
  · intro i j
    rw [famMatGroup, ← real_inner_self_eq_norm_sq, famMatBlockProd]
    norm_num
  · intro i
    simp only [famMatGroup]
    exact famMatSum i
  · intro i j k
    rw [famMatGroup,famMatGroup,famMatBlockProd]
    by_cases h : j = k <;> norm_num [h]

theorem cohOne {T : Finset (Fin m)} {x : Vec m} (ht : T.card ≤ 1) (hx : OnSet T x) :
    x = 0 ∨ ∃ i ∈ T, x = x i • EuclideanSpace.single i (1:ℝ) := by
  by_cases h : T.Nonempty
  · obtain ⟨i, hi⟩ := h
    refine Or.inr ⟨i, hi, ?_⟩
    ext j
    by_cases e : j = i
    · subst j; simp
    · simp [e, hx j (fun hj => e (Finset.card_le_one_iff.mp ht hj hi))]
  · left
    ext j
    exact hx j (fun hj => h ⟨j,hj⟩)

theorem cohROP {F : Vec m →ₗ[ℝ] Vec p}
    (hi : ∀ i j, i ≠ j → |⟪column F i,column F j⟫| ≤ 21 / 100) (t : ℕ) :
    ROP F 1 t (21 / 100 * Real.sqrt t) := by
  refine ⟨by positivity, fun T U ht hu h x y hx hy => ?_⟩
  rcases cohOne ht hx with rfl|⟨i,hI,he⟩
  · simp
  have q : (∑ j ∈ U, y j • EuclideanSpace.single j (1:ℝ)) = y := by
    ext k
    by_cases h' : k ∈ U
    · simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply, h']
    · simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply, h', hy k h']
  have a : (∑ j ∈ U, |y j|) ≤ Real.sqrt t * ‖y‖ := by
    have l := Real.sum_mul_le_sqrt_mul_sqrt U (fun _ => (1:ℝ)) (fun j => |y j|)
    have u : (∑ j ∈ U, (y j)^2) = ‖y‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_subset (Finset.subset_univ U) fun j _ hj => by simp [hy j hj]
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs, u,
      Real.sqrt_sq (norm_nonneg _)] at l
    exact l.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hu))
      (norm_nonneg _))
  have z : |⟪column F i, F y⟫| ≤ 21 / 100 * (Real.sqrt t * ‖y‖) := by
    conv_lhs => rw [← q, map_sum, inner_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 21 / 100))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [map_smul, real_inner_smul_right, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hi i j fun e => Finset.disjoint_left.mp h hI (e.symm ▸ hj)) (abs_nonneg _)
  rw [he, map_smul, real_inner_smul_left, abs_mul, norm_smul]
  simpa [column, mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left z (abs_nonneg (x i))

theorem fixedCoherence {N : ℕ} (hN : 1 ≤ N)
    {F : Vec (N*4+1) →ₗ[ℝ] Vec (N*3+1)} (hF : FamSpec N F) :
    Delta F 1 (21/100) ∧ Theta F 1 1 (21/100) ∧ Theta F 1 2 (21/100 * Real.sqrt 2) ∧
    (21/100 : ℝ) + 2*(21/100) + 21/100 * Real.sqrt 2 < 1 := by
  have hn := hF.1
  have hi := hF.2.1
  have r : RIP F 1 (21/100) := by
    refine ⟨by norm_num, ?_⟩
    rintro x ⟨T,ht,hx⟩
    rcases cohOne ht hx with rfl|⟨i,_,he⟩
    · simp
    rw [he, map_smul, norm_smul, norm_smul, mul_pow, mul_pow]
    simp only [PiLp.norm_single, norm_one]
    have l := mul_le_mul_of_nonneg_left (hn i).1 (sq_nonneg ‖x i‖)
    have u := mul_le_mul_of_nonneg_left (hn i).2 (sq_nonneg ‖x i‖)
    unfold column at l u
    constructor <;> nlinarith [sq_nonneg ‖x i‖]
  let t : Fin N := ⟨0,hN⟩
  let i := grp t 0
  let j := grp t 1
  let k := grp t 2
  have hgrp : Function.Injective (grp t) := by
    intro a b hab
    exact congrArg Prod.snd (finProdFinEquiv.injective (Fin.succ_injective _ hab))
  have ij : i ≠ j := fun h => (by decide : (0:Fin 4) ≠ 1) (hgrp h)
  have ik : i ≠ k := fun h => (by decide : (0:Fin 4) ≠ 2) (hgrp h)
  have jk : j ≠ k := fun h => (by decide : (1:Fin 4) ≠ 2) (hgrp h)
  let e := fun l : Fin (N*4+1) => (EuclideanSpace.single l 1 : Vec (N*4+1))
  have eon (l) : OnSet {l} (e l) := by
    intro a ha
    simp [e, mt mem_singleton.mpr ha]
  have en (l) : ‖e l‖ = 1 := by simp [e]
  have iii : ‖F (e i)‖^2 = 79/100 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (hF.2.2.2.2 t 0 0).trans (by norm_num)
  have iij : ⟪F (e i), F (e j)⟫ = -21/100 :=
    (hF.2.2.2.2 t 0 1).trans (by norm_num)
  have iik : ⟪F (e i), F (e k)⟫ = -21/100 :=
    (hF.2.2.2.2 t 0 2).trans (by norm_num)
  refine ⟨⟨r,?_⟩,⟨by simpa using cohROP hi 1,?_⟩,⟨cohROP hi 2,?_⟩,?_⟩
  · intro d hd
    have z := (hd.2 _ ⟨{i},by simp,eon i⟩).1
    rw [iii, en] at z
    linarith
  · intro b hb
    have z := hb.2 {i} {j} (by simp) (by simp) (by simp [ij]) _ _ (eon i) (eon j)
    rw [iij, en, en] at z
    norm_num at z
    exact z
  · intro a ha
    have hsum : OnSet {j,k} (e j + e k) := by
      intro l hl
      simp only [mem_insert,mem_singleton,not_or] at hl
      simp [e, hl.1, hl.2]
    have hn' : ‖e j + e k‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg (e j + e k)), norm_add_sq_real, en, en,
        ripOrth (by simp [jk]) (eon j) (eon k)]
      norm_num
    have z := ha.2 {i} {j,k} (by simp) (by simp [jk]) (by simp [ij,ik]) _ _ (eon i) hsum
    rw [map_add, inner_add_right, iij, iik, en, hn'] at z
    norm_num at z
    apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.sqrt 2)
    rw [mul_assoc, Real.mul_self_sqrt (by norm_num)]
    linarith
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      sq_nonneg (Real.sqrt 2 - 3/2)]

noncomputable def harmVec (N : ℕ) : Vec (N*4+1) :=
  WithLp.toLp 2 (Fin.cases 0 (fun j =>
    1 / (4 * (((j.val / 4 : ℕ) : ℝ) + 1))))

theorem harmAt {N : ℕ} (i : Fin N) (j : Fin 4) :
    harmVec N (grp i j) = 1 / (4 * ((i.val : ℝ) + 1)) := by
  change 1 / (4 * ((((j.val + 4*i.val) / 4 : ℕ) : ℝ) + 1)) = _
  rw [show (j.val + 4*i.val)/4 = i.val by omega]

theorem harmSort (N : ℕ) : Compressible 1 1 (harmVec N) := by
  let σ := finRotate (N*4+1)
  have eq (i : Fin (N*4+1)) (h : i ≠ Fin.last (N*4)) :
      |harmVec N (σ i)| = 1 / (4 * (((i.val / 4 : ℕ) : ℝ) + 1)) := by
    have hi : σ i = (⟨i.val, Fin.val_lt_last h⟩ : Fin (N*4)).succ :=
      Fin.ext (coe_finRotate_of_ne_last h)
    rw [hi]
    exact abs_of_pos (by change (0:ℝ) < 1 / (4 * (((i.val / 4 : ℕ) : ℝ) + 1)); positivity)
  have last : |harmVec N (σ (Fin.last (N*4)))| = 0 := by
    unfold σ
    rw [finRotate_last]
    simp [harmVec]
  refine ⟨σ, ?_, ?_⟩
  · intro i j hij
    change |harmVec N (σ j)| ≤ |harmVec N (σ i)|
    by_cases hj : j = Fin.last (N*4)
    · rw [hj,last]
      exact abs_nonneg _
    have hi : i ≠ Fin.last (N*4) := by
      intro h
      exact hj (le_antisymm (Fin.le_last _) (h ▸ hij))
    rw [eq i hi, eq j hj]
    apply one_div_le_one_div_of_le (by positivity)
    have h : (i.val/4 : ℕ) ≤ j.val/4 := Nat.div_le_div_right hij
    exact mul_le_mul_of_nonneg_left (add_le_add_left (by exact_mod_cast h) _) (by norm_num)
  · intro j
    rw [one_mul, Real.rpow_neg_one, ← one_div]
    by_cases hj : j = Fin.last (N*4)
    · rw [hj, last]; positivity
    rw [eq j hj]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show j.val + 1 ≤ 4 * (j.val / 4 + 1) by omega)

theorem harmImage {N : ℕ} (F : Vec (N*4+1) →ₗ[ℝ] Vec (N*3+1)) (hf : FamSpec N F) :
    F (harmVec N) =
    ((∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1))) / 5) • column F 0 := by
  have e : (∑ j, harmVec N j • EuclideanSpace.single j (1:ℝ)) = harmVec N := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin (N*4+1)) ℝ).sum_repr (harmVec N)
  conv_lhs => rw [← e, map_sum]
  simp only [map_smul]
  change (∑ j, harmVec N j • column F j) = _
  rw [Fin.sum_univ_succ, show harmVec N 0 = 0 by rfl, zero_smul, zero_add,
    ← Equiv.sum_comp (finProdFinEquiv : Fin N × Fin 4 ≃ _), Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, harmVec N (grp i j) • column F (grp i j)) = _
  simp_rw [harmAt]
  rw [← Finset.smul_sum, hf.2.2.2.1 i, smul_smul]
  congr 1
  field_simp

theorem harmonicExample (C : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ x : Vec (N*4+1), Compressible 1 1 x ∧ x 0 = 0 ∧
      ∃ R : ℝ, C < R ∧ 0 < R ∧ ∀ F : Vec (N*4+1) →ₗ[ℝ] Vec (N*3+1),
        FamSpec N F → F x = R • column F 0 := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (Filter.eventually_gt_atTop (max (5*C) 0))
  obtain ⟨N, hn, hu⟩ := ((Filter.eventually_ge_atTop 1).and h).exists
  refine ⟨N,hn,harmVec N,harmSort N,rfl,
    (∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1))) / 5, ?_, ?_, fun F hF => harmImage F hF⟩
  · linarith [(max_lt_iff.mp hu).1]
  · linarith [(max_lt_iff.mp hu).2]

/-- Theorem 5.1. A uniform rate with constant depending on the signal class. -/
def claim_8 : Prop :=
  ∀ s B : ℝ, 1 ≤ s → 0 ≤ B → ∃ C : ℝ, 0 < C ∧
    ∀ (m K S : ℕ) (F : Vec m →ₗ[ℝ] Vec K) (d b a : ℝ),
      1 ≤ S → S ≤ K → 3*S ≤ m → Delta F S d → Theta F S S b → Theta F S (2*S) a →
      d + 2*b + a < 1 →
      let ratio := (K : ℝ) / S
      ∀ x z : Vec m, Compressible s B x → OptimalL1 F x z →
        ‖x - z‖ ≤ C * ((K : ℝ) / ratio) ^ (-(s - 1/2))

theorem largeError {N : ℕ} (hN : 1 ≤ N)
    (x : Vec (N*4+1)) (hx : Compressible 1 1 x) (h0 : x 0 = 0)
    (R : ℝ) (hr : 0 < R)
    (F : Vec (N*4+1) →ₗ[ℝ] Vec (N*3+1)) (hf : F x = R • column F 0)
    {d b a : ℝ} (hd : Delta F 1 d) (hb : Theta F 1 1 b) (ha : Theta F 1 2 a)
    (h : d + 2*b + a < 1) :
    ∃ z, Compressible 1 1 x ∧ OptimalL1 F x z ∧ R ≤ ‖x-z‖ := by
  let u : Vec (N*4+1) := EuclideanSpace.single 0 1
  let z := R • u
  have hz : F z = F x := by rw [hf]; exact map_smul F R u
  have hsp : Sparse 1 z := by
    refine ⟨{0}, by simp, fun i hi => ?_⟩
    have hn : i ≠ 0 := mt mem_singleton.mpr hi
    simp [z,u,hn]
  have hmin := prove_claim_3 _ _ 1 F d b a le_rfl (by omega) hd hb ha
    (by linarith [hb.1.1]) z hsp
  refine ⟨z,hx,⟨hz,fun y hy => ?_⟩,?_⟩
  · by_cases he : y = z
    · rw [he]
    · exact (hmin y (hy.trans hz.symm) he).le
  · have hl := abs_real_inner_le_norm (x-z) u
    simpa [u, z, EuclideanSpace.inner_single_right, h0, abs_of_pos hr] using hl

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  obtain ⟨C, _, hC⟩ := h 1 1 le_rfl zero_le_one
  obtain ⟨N,hn,x,hx,h0,R,hr,hR,H⟩ := harmonicExample C
  obtain ⟨F,hF⟩ := famExists N
  obtain ⟨hd,hb,ha,hs⟩ := fixedCoherence hn hF
  obtain ⟨z,hx',hz,he⟩ := largeError hn x hx h0 R hR F (H F hF) hd hb ha hs
  have hi := hC _ _ 1 F _ _ _ le_rfl (by omega) (by omega) hd hb ha hs x z hx' hz
  have hk : ((N*3+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have bound : ‖x-z‖ ≤ C := by
    simpa only [Nat.cast_one, div_one, div_self hk, Real.one_rpow, mul_one] using hi
  exact hr.not_ge (he.trans bound)

end Audit.A3696
