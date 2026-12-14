import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3731

open Finset
open scoped Classical RealInnerProductSpace
abbrev srV (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev srF (m : ℕ) := Finset (Fin m)
abbrev srMat (n m : ℕ) := srV m →ₗ[ℝ] srV n
variable {m n S M : ℕ}
noncomputable def srL (x : srV m) (T : srF m) := ∑ i ∈ T, |x i|
noncomputable def srSupport (x : srV m) := univ.filter fun i => x i ≠ 0
noncomputable def srCut (x : srV m) (T : srF m) : srV m :=
  WithLp.toLp 2 fun i => if i ∈ T then x i else 0
def srOn (x : srV m) (T : srF m) := ∀ i, i ∉ T → x i = 0
def srRIP (A : srMat n m) (S : ℕ) (d : ℝ) :=
  0 ≤ d ∧ ∀ T : srF m, T.card ≤ S → ∀ x : srV m, srOn x T →
    (1-d)*‖x‖^2 ≤ ‖A x‖^2 ∧ ‖A x‖^2 ≤ (1+d)*‖x‖^2
def srLeast (A : srMat n m) (δ : ℕ → ℝ) :=
  ∀ S : ℕ, IsLeast {d | srRIP A S d} (δ S)
def srStable (δ : ℕ → ℝ) (S : ℕ) := δ (3*S) + 3*δ (4*S) < 2
def srP1 (A : srMat n m) (y : srV n) (w : srV m) :=
  A w = y ∧ ∀ z, A z = y → srL w univ ≤ srL z univ
def srP2 (A : srMat n m) (y : srV n) (ε : ℝ) (w : srV m) :=
  ‖A w-y‖ ≤ ε ∧ ∀ z, ‖A z-y‖ ≤ ε → srL w univ ≤ srL z univ
def srTrial (A : srMat n m) (x h : srV m) (e : srV n) (ε : ℝ) :=
  ‖e‖ ≤ ε ∧ srP2 A (A x+e) ε (x+h)
def srBest (x : srV m) (S : ℕ) (T : srF m) :=
  T.card = S ∧ ∀ i ∈ T, ∀ j, j ∉ T → |x j| ≤ |x i|
lemma srRIPAt {A : srMat n m} {δ : ℕ → ℝ} (hd : srLeast A δ) (k : ℕ) :
    srRIP A k (δ k) := (hd k).1
lemma srDeltaMono {A : srMat n m} {δ : ℕ → ℝ} (hd : srLeast A δ) : Monotone δ := by
  intro a b h
  have he := srRIPAt hd b
  exact (hd a).2 ⟨he.1,fun T ht => he.2 T (ht.trans h)⟩
lemma srDeltaHalf {A : srMat n m} {δ : ℕ → ℝ} (hd : srLeast A δ) (hs : srStable δ S) :
    δ (3*S) < 1/2 := by
  unfold srStable at hs
  linarith [srDeltaMono hd (show 3*S ≤ 4*S by omega)]
lemma srCutAt (x : srV m) (T : srF m) (i : Fin m) :
    srCut x T i = if i ∈ T then x i else 0 := rfl
lemma srCutOn (x : srV m) (T : srF m) : srOn (srCut x T) T :=
  fun i hi => by rw [srCutAt,if_neg hi]
lemma srCutSq (x : srV m) (T : srF m) : ‖srCut x T‖^2 = ∑ i ∈ T, (x i)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,←sum_subset (subset_univ T)
    (fun i _ hi => by rw [srCutOn x T i hi];norm_num)]
  exact sum_congr rfl fun i hi => by rw [srCutAt,if_pos hi]
lemma srCutSplit (x : srV m) (T : srF m) : srCut x T + srCut x Tᶜ = x := by
  ext i
  by_cases hi : i ∈ T <;> simp [srCutAt,hi]
lemma srCutAdd (x : srV m) (T : srF m) : ‖x‖^2 = ‖srCut x T‖^2 + ‖srCut x Tᶜ‖^2 := by
  rw [srCutSq,srCutSq,sum_add_sum_compl,EuclideanSpace.real_norm_sq_eq]
lemma srLSplit (x : srV m) (T : srF m) : srL x T + srL x Tᶜ = srL x univ := by
  unfold srL
  rw [sum_add_sum_compl]
lemma srLpos (x : srV m) (T : srF m) : 0 ≤ srL x T := sum_nonneg fun _ _ => abs_nonneg _
lemma srCutMono (x : srV m) {T U : srF m} (h : T ⊆ U) : ‖srCut x T‖ ≤ ‖srCut x U‖ := by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),srCutSq,srCutSq]
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _
lemma srCS (x : srV m) (T : srF m) : srL x T ^ 2 ≤ (T.card:ℝ)*‖srCut x T‖^2 := by
  rw [srCutSq]
  simpa [srL,sq_abs] using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => |x i|)
lemma srCS' (x : srV m) (T : srF m) : srL x T ≤ Real.sqrt T.card * ‖srCut x T‖ := by
  rw [←sq_le_sq₀ (srLpos _ _) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  exact srCS _ _
lemma srSuppL (x : srV m) : srL x (srSupport x)ᶜ = 0 := by
  refine sum_eq_zero fun i hi => ?_
  simp [srSupport] at hi
  rw [hi,abs_zero]
lemma srTrialBound {A : srMat n m} {x h : srV m} {e : srV n} {ε : ℝ}
    (ht : srTrial A x h e ε) :
    ‖A x-(A x+e)‖ ≤ ε ∧ srL (x+h) univ ≤ srL x univ := by
  have he : ‖A x-(A x+e)‖ ≤ ε := by simpa using ht.1
  exact ⟨he,ht.2.2 _ he⟩
def claim_18 : Prop := ∀ (n m : ℕ) (A : srMat n m) (x h : srV m) (e : srV n) (ε : ℝ),
  srTrial A x h e ε →
  let y := A x+e
  ‖A (x+h)-A x‖ ≤ ‖A (x+h)-y‖ + ‖A x-y‖ ∧ ‖A (x+h)-y‖ + ‖A x-y‖ ≤ 2*ε
theorem prove_claim_18 : claim_18 := by
  intro n m A x h e ε ht y
  constructor
  · rw [norm_sub_rev (A x) y]
    simpa only [dist_eq_norm] using dist_triangle (A (x+h)) y (A x)
  · rw [two_mul]
    exact add_le_add ht.2.1 (srTrialBound ht).1
lemma srTube {A : srMat n m} {x h : srV m} {e : srV n} {ε : ℝ}
    (ht : srTrial A x h e ε) : ‖A h‖ ≤ 2*ε := by
  have he := prove_claim_18 n m A x h e ε ht
  simpa only [map_add,add_sub_cancel_left] using he.1.trans he.2
lemma srLower (x h : srV m) (T : srF m) : srL x T - srL h T ≤ srL (x+h) T := by
  unfold srL
  rw [← sum_sub_distrib]
  exact sum_le_sum fun i _ => by simpa using abs_sub_abs_le_abs_sub (x i) (-h i)
lemma srConeGeneral {x h : srV m} (hh : srL (x+h) univ ≤ srL x univ) (T : srF m) :
    srL x T - srL h T - srL x Tᶜ + srL h Tᶜ ≤ srL (x+h) T + srL (x+h) Tᶜ ∧
    srL (x+h) T + srL (x+h) Tᶜ ≤ srL x univ ∧
    srL h Tᶜ ≤ srL h T + 2*srL x Tᶜ := by
  have h1 := srLower x h T
  have h2 := srLower h x Tᶜ
  rw [add_comm h x] at h2
  have ht := srLSplit x T
  rw [←srLSplit (x+h) T] at hh
  exact ⟨by linarith,hh,by linarith⟩
def claim_30 : Prop := ∀ (n m S : ℕ) (A : srMat n m) (x h : srV m) (e : srV n) (ε : ℝ)
    (T : srF m), srTrial A x h e ε → srBest x S T →
  srL x T - srL h T - srL x Tᶜ + srL h Tᶜ ≤ srL (x+h) T + srL (x+h) Tᶜ ∧
    srL (x+h) T + srL (x+h) Tᶜ ≤ srL x univ ∧
    srL h Tᶜ ≤ srL h T + 2*srL x Tᶜ
theorem prove_claim_30 : claim_30 := by
  intro n m S A x h e ε T ht _
  exact srConeGeneral (srTrialBound ht).2 T
def claim_19 : Prop := ∀ (n m : ℕ) (A : srMat n m) (x h : srV m) (e : srV n) (ε : ℝ),
  srTrial A x h e ε →
  let T := srSupport x
  srL x univ - srL h T + srL h Tᶜ ≤ srL (x+h) univ ∧
    srL (x+h) univ ≤ srL x univ ∧ srL h Tᶜ ≤ srL h T
theorem prove_claim_19 : claim_19 := by
  intro n m A x h e ε ht
  have he := (srTrialBound ht).2
  obtain ⟨ha,_,hb⟩ := srConeGeneral he (srSupport x)
  have hx := srLSplit x (srSupport x)
  rw [srSuppL] at hx ha hb
  rw [srLSplit] at ha
  exact ⟨by linarith,he,by linarith⟩



def srBefore (h : srV m) (i j : Fin m) :=
  |h j| < |h i| ∨ (|h j| = |h i| ∧ i < j)
noncomputable def srRank (h : srV m) (U : srF m) (i : Fin m) :=
  (U.filter fun j => srBefore h j i).card
structure srSort (h : srV m) (U : srF m) (f : Fin m → ℕ) : Prop where
  bij : Set.InjOn f U
  ran : U.image f = range U.card
  sorted : ∀ i ∈ U, ∀ j ∈ U, f i < f j → |h j| ≤ |h i|
lemma srTransBefore {h : srV m} {i j k : Fin m}
    (a : srBefore h i j) (b : srBefore h j k) : srBefore h i k := by
  rcases a with a|⟨a,h1⟩ <;> rcases b with b|⟨b,h2⟩
  · exact Or.inl (b.trans a)
  · exact Or.inl (b.trans_lt a)
  · exact Or.inl (b.trans_eq a)
  · exact Or.inr ⟨b.trans a,h1.trans h2⟩
lemma srRankLt {h : srV m} {U : srF m} {i j : Fin m} (hi : i ∈ U)
    (he : srBefore h i j) : srRank h U i < srRank h U j := by
  refine card_lt_card ⟨?_,?_⟩
  · intro k hk
    obtain ⟨hk,hh⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hk,srTransBefore hh he⟩
  · intro hh
    have hz := (mem_filter.mp (hh (mem_filter.mpr ⟨hi,he⟩))).2
    simp [srBefore] at hz
lemma srRanking (h : srV m) (U : srF m) : srSort h U (srRank h U) := by
  have hin : Set.InjOn (srRank h U) U := by
    intro i hi j hj e
    rcases lt_trichotomy |h i| |h j| with ha|ha|ha
    · exact False.elim ((srRankLt hj (Or.inl ha)).ne e.symm)
    · rcases lt_trichotomy i j with hb|hb|hb
      · exact False.elim ((srRankLt hi (Or.inr ⟨ha.symm,hb⟩)).ne e)
      · exact hb
      · exact False.elim ((srRankLt hj (Or.inr ⟨ha,hb⟩)).ne e.symm)
    · exact False.elim ((srRankLt hi (Or.inl ha)).ne e)
  refine ⟨hin,?_,?_⟩
  · apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      rw [mem_range]
      refine card_lt_card ⟨filter_subset _ _,?_⟩
      intro hh
      have hz := (mem_filter.mp (hh hj)).2
      simp [srBefore] at hz
    · rw [card_range,card_image_of_injOn hin]
  · intro i hi j hj hlt
    by_contra! hz
    exact hlt.asymm (srRankLt hj (Or.inl hz))
lemma srRankBound {h : srV m} {U : srF m} {f : Fin m → ℕ} (hs : srSort h U f)
    {i : Fin m} (hi : i ∈ U) : f i < U.card :=
  mem_range.mp (hs.ran ▸ mem_image_of_mem f hi)
noncomputable def srBlock (U : srF m) (f : Fin m → ℕ) (M j : ℕ) : srF m :=
  U.filter fun i => f i/M = j
noncomputable def srHead (T : srF m) (f : Fin m → ℕ) (M : ℕ) :=
  T ∪ srBlock Tᶜ f M 0
noncomputable def srTail (h : srV m) (T : srF m) (f : Fin m → ℕ) (M j : ℕ) :=
  srCut h (srBlock Tᶜ f M (j+1))
noncomputable def srSum (h : srV m) (T : srF m) (f : Fin m → ℕ) (M : ℕ) :=
  ∑ j ∈ range m, ‖srTail h T f M j‖
lemma srBlockMem {U : srF m} {f : Fin m → ℕ} {j : ℕ} {i : Fin m} (hm : 0 < M) :
    i ∈ srBlock U f M j ↔ i ∈ U ∧ j*M ≤ f i ∧ f i < (j+1)*M := by
  unfold srBlock
  rw [mem_filter,← Nat.le_div_iff_mul_le hm,← Nat.div_lt_iff_lt_mul hm]
  apply and_congr_right
  intro _
  omega
lemma srBlockImage {h : srV m} {U : srF m} {f : Fin m → ℕ}
    (hs : srSort h U f) (hm : 0 < M) (j : ℕ) :
    (srBlock U f M j).image f = Ico (j*M) (min U.card ((j+1)*M)) := by
  ext k
  rw [mem_image,mem_Ico,lt_min_iff]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨h1,h2,h3⟩ := (srBlockMem hm).mp hi
    exact ⟨h2,srRankBound hs h1,h3⟩
  · rintro ⟨ha,hb,hc⟩
    have he : k ∈ U.image f := by rw [hs.ran,mem_range];exact hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact ⟨i,(srBlockMem hm).mpr ⟨hi,ha,hc⟩,rfl⟩
lemma srBlockSize {h : srV m} {U : srF m} {f : Fin m → ℕ}
    (hs : srSort h U f) (hm : 0 < M) (j : ℕ) :
    (srBlock U f M j).card = min U.card ((j+1)*M) - j*M := by
  have hi : Set.InjOn f (srBlock U f M j) := hs.bij.mono (filter_subset _ _)
  rw [←card_image_of_injOn hi,srBlockImage hs hm,Nat.card_Ico]
lemma srBlockLe {h : srV m} {U : srF m} {f : Fin m → ℕ}
    (hs : srSort h U f) (hm : 0 < M) (j : ℕ) :
    (srBlock U f M j).card ≤ M := by
  rw [srBlockSize hs hm,add_mul,one_mul]
  omega
lemma srHeadSize {h : srV m} {T : srF m} {f : Fin m → ℕ}
    (hs : srSort h Tᶜ f) (hm : 0 < M) : (srHead T f M).card ≤ M + T.card := by
  unfold srHead
  exact (card_union_le _ _).trans (by linarith [srBlockLe hs hm 0])
lemma srHeadDisj {T : srF m} {f : Fin m → ℕ} (M j : ℕ) :
    Disjoint (srHead T f M) (srBlock Tᶜ f M (j+1)) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨h1,h2⟩ := mem_filter.mp hj
  rcases mem_union.mp hi with he|he
  · exact mem_compl.mp h1 he
  · have h3 := (mem_filter.mp he).2
    omega
def claim_21 : Prop := ∀ (m : ℕ) (h : srV m) (T : srF m) (f : Fin m → ℕ),
  srSort h Tᶜ f → ∀ i ∈ Tᶜ, |h i| ≤ srL h Tᶜ / ((f i:ℝ)+1)
theorem prove_claim_21 : claim_21 := by
  intro m h T f hs i hi
  have ht := srRankBound hs hi
  let B := Tᶜ.filter fun j => f j ≤ f i
  have he : B.image f = range (f i+1) := by
    ext k
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact Nat.lt_succ_of_le (mem_filter.mp hj).2
    · intro hk
      have hf : k ∈ Tᶜ.image f := by rw [hs.ran,mem_range];omega
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
      exact ⟨j,mem_filter.mpr ⟨hj,Nat.le_of_lt_succ hk⟩,rfl⟩
  have hc : B.card = f i + 1 := by
    rw [←card_image_of_injOn (hs.bij.mono (filter_subset _ _)),he,card_range]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _j ∈ B, |h i| := by simp [hc,mul_comm]
    _ ≤ srL h B := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hj,hf⟩ := mem_filter.mp hj
      rcases hf.eq_or_lt with hq|hq
      · rw [hs.bij hj hi hq]
      · exact hs.sorted j hj i hi hq
    _ ≤ srL h Tᶜ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _



lemma srBlockAvg {h : srV m} {U : srF m} {f : Fin m → ℕ}
    (hs : srSort h U f) (hm : 0 < M) (j : ℕ) (i : Fin m)
    (hi : i ∈ srBlock U f M (j+1)) : |h i| ≤ srL h (srBlock U f M j)/M := by
  obtain ⟨hi',hl,_⟩ := (srBlockMem hm).mp hi
  have hc : (srBlock U f M j).card = M := by
    rw [srBlockSize hs hm,min_eq_right (hl.trans (srRankBound hs hi').le),add_mul,one_mul]
    omega
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _k ∈ srBlock U f M j, |h i| := by simp [hc,mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk,_,hf⟩ := (srBlockMem hm).mp hk
      exact hs.sorted _ hk _ hi' (hf.trans_le hl)
lemma srBlockEnergy {h : srV m} {U : srF m} {f : Fin m → ℕ}
    (hs : srSort h U f) (hm : 0 < M) (j : ℕ) :
    ‖srCut h (srBlock U f M (j+1))‖^2 ≤ srL h (srBlock U f M j)^2/M := by
  rw [srCutSq]
  let c := srL h (srBlock U f M j)
  have hc : 0 ≤ c := srLpos _ _
  have hM : (0:ℝ) < M := by exact_mod_cast hm
  calc
    _ ≤ ∑ _i ∈ srBlock U f M (j+1), (c/M)^2 := by
      exact sum_le_sum fun i hi => sq_le_sq.mpr
        ((srBlockAvg hs hm j i hi).trans (le_abs_self _))
    _ ≤ M*(c/(M:ℝ))^2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast srBlockLe hs hm (j+1)) (sq_nonneg _)
    _ = c^2/M := by field_simp
lemma srBlockL1 {h : srV m} {U : srF m} {f : Fin m → ℕ}
    (hs : srSort h U f) (M : ℕ) :
    (∑ j ∈ range m, srL h (srBlock U f M j)) = srL h U := by
  have he (i) (hi : i ∈ U) : f i/M ∈ range m := by
    rw [mem_range]
    exact lt_of_le_of_lt (Nat.div_le_self _ _)
      ((srRankBound hs hi).trans_le (by simpa using card_le_univ U))
  exact sum_fiberwise_of_maps_to he (fun i => |h i|)
noncomputable def srEval (i : Fin m) : srV m →ₗ[ℝ] ℝ :=
  ⟨⟨fun x => x i,fun _ _ => rfl⟩,fun _ _ => rfl⟩
lemma srCutExpand (h : srV m) (U : srF m) :
    srCut h U = ∑ i ∈ U, srCut h {i} := by
  ext k
  change srCut h U k = srEval k _
  rw [map_sum,srCutAt]
  change _ = ∑ i ∈ U, srCut h {i} k
  by_cases hk : k ∈ U
  · rw [if_pos hk,sum_eq_single_of_mem k hk]
    · simp [srCutAt]
    · intro i _ hne
      simp [srCutAt,hne.symm]
  · rw [if_neg hk]
    refine (sum_eq_zero fun i hi => ?_).symm
    simp [srCutAt,show k ≠ i from fun e => hk (e.symm ▸ hi)]
lemma srCutTail {h : srV m} {T : srF m} {f : Fin m → ℕ}
    (hs : srSort h Tᶜ f) (M : ℕ) :
    srCut h (srHead T f M)ᶜ = ∑ j ∈ range m, srTail h T f M j := by
  let U := (srHead T f M)ᶜ
  let g := fun i => f i/M-1
  have he (i) (hi : i ∈ U) : g i ∈ range m := by
    have ht := mem_compl.mpr fun hh => mem_compl.mp hi (mem_union_left _ hh)
    rw [mem_range]
    exact lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.div_le_self _ _))
      ((srRankBound hs ht).trans_le (by simpa using card_le_univ Tᶜ))
  have he' (j : ℕ) : U.filter (fun i => g i = j) = srBlock Tᶜ f M (j+1) := by
    ext i
    constructor
    · intro h1
      obtain ⟨hi,hg⟩ := mem_filter.mp h1
      have ht : i ∈ Tᶜ := mem_compl.mpr fun hx => mem_compl.mp hi (mem_union_left _ hx)
      have hn : f i/M ≠ 0 := fun hz => mem_compl.mp hi (mem_union_right _ (mem_filter.mpr ⟨ht,hz⟩))
      refine mem_filter.mpr ⟨ht,?_⟩
      unfold g at hg
      exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)).symm.trans (congrArg (·+1) hg)
    · intro hi
      refine mem_filter.mpr ⟨mem_compl.mpr fun hz => disjoint_left.mp (srHeadDisj M j) hz hi,?_⟩
      unfold g
      rw [(mem_filter.mp hi).2,Nat.add_sub_cancel]
  rw [srCutExpand,←sum_fiberwise_of_maps_to he (fun i => srCut h {i})]
  exact sum_congr rfl fun j _ => by rw [he'];exact (srCutExpand _ _).symm
lemma srSplit {h : srV m} {T : srF m} {f : Fin m → ℕ}
    (hs : srSort h Tᶜ f) (M : ℕ) :
    h = srCut h (srHead T f M) + ∑ j ∈ range m, srTail h T f M j := by
  rw [←srCutTail hs,srCutSplit]
lemma srTailBound {h : srV m} {T : srF m} {f : Fin m → ℕ}
    (hs : srSort h Tᶜ f) (M : ℕ) :
    ‖srCut h (srHead T f M)ᶜ‖ ≤ srSum h T f M := by
  rw [srCutTail hs]
  exact norm_sum_le _ _
lemma srSumBound {h : srV m} {T : srF m} {f : Fin m → ℕ}
    (hs : srSort h Tᶜ f) (hm : 0 < M) :
    srSum h T f M ≤ srL h Tᶜ / Real.sqrt M := by
  rw [←srBlockL1 hs M,sum_div]
  refine sum_le_sum fun j _ => ?_
  rw [←sq_le_sq₀ (norm_nonneg _) (div_nonneg (srLpos _ _) (Real.sqrt_nonneg _)),div_pow,
    Real.sq_sqrt (by positivity)]
  exact srBlockEnergy hs hm j
noncomputable def srRho (T : srF m) (M : ℕ) := (T.card : ℝ)/M
noncomputable def srEta (x : srV m) (T : srF m) := srL x Tᶜ/Real.sqrt T.card
lemma srSparseBound {h : srV m} {T : srF m} {M : ℕ}
    (hc : srL h Tᶜ ≤ srL h T) :
    srL h Tᶜ / Real.sqrt M ≤ srL h T / Real.sqrt M ∧
    srL h T / Real.sqrt M ≤ Real.sqrt (srRho T M) * ‖srCut h T‖ := by
  refine ⟨div_le_div_of_nonneg_right hc (Real.sqrt_nonneg _),?_⟩
  rw [srRho,Real.sqrt_div (by positivity),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (srCS' h T) (Real.sqrt_nonneg _)
def claim_25 : Prop := ∀ (m M : ℕ) (h : srV m) (T : srF m) (f : Fin m → ℕ),
  0 < M → srSort h Tᶜ f → srL h Tᶜ ≤ srL h T →
  srSum h T f M ≤ Real.sqrt (srRho T M)*‖srCut h T‖
theorem prove_claim_25 : claim_25 := by
  intro m M h T f hm hs hc
  obtain ⟨h1,h2⟩ := srSparseBound (M := M) hc
  exact (srSumBound hs hm).trans (h1.trans h2)
def claim_29 : Prop := ∀ (m M : ℕ) (h : srV m) (T : srF m) (f : Fin m → ℕ),
  0 < M → srSort h Tᶜ f → srL h Tᶜ ≤ srL h T →
  (∀ j, (∀ i ∈ srBlock Tᶜ f M (j+1), |h i| ≤ srL h (srBlock Tᶜ f M j)/M) ∧
    ‖srTail h T f M j‖^2 ≤ srL h (srBlock Tᶜ f M j)^2/M) ∧
  srSum h T f M ≤ (∑ j ∈ range m, srL h (srBlock Tᶜ f M j))/Real.sqrt M ∧
  (∑ j ∈ range m, srL h (srBlock Tᶜ f M j))/Real.sqrt M ≤ srL h T/Real.sqrt M ∧
  srL h T/Real.sqrt M ≤ Real.sqrt (srRho T M) * ‖srCut h T‖
theorem prove_claim_29 : claim_29 := by
  intro m M h T f hm hs hc
  rw [srBlockL1 hs M]
  exact ⟨fun j => ⟨srBlockAvg hs hm j,srBlockEnergy hs hm j⟩,srSumBound hs hm,srSparseBound hc⟩
def claim_23 : Prop := ∀ (m M : ℕ) (h : srV m) (T : srF m) (f : Fin m → ℕ),
  0 < M → srSort h Tᶜ f → srL h Tᶜ ≤ srL h T →
  let H := srHead T f M
  ‖h‖^2 = ‖srCut h H‖^2 + ‖srCut h Hᶜ‖^2 ∧
    ‖h‖^2 ≤ (1+srRho T M)*‖srCut h H‖^2
theorem prove_claim_23 : claim_23 := by
  intro m M h T f hm hs hc H
  have hle : ‖srCut h Hᶜ‖ ≤ Real.sqrt (srRho T M)*‖srCut h H‖ := by
    exact (srTailBound hs M).trans ((prove_claim_25 m M h T f hm hs hc).trans
      (mul_le_mul_of_nonneg_left (srCutMono h subset_union_left) (Real.sqrt_nonneg _)))
  have he := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [mul_pow,Real.sq_sqrt (by unfold srRho;positivity)] at he
  exact ⟨srCutAdd h H,by rw [srCutAdd h H];linarith⟩



noncomputable def srC (δ : ℕ → ℝ) (s M : ℕ) :=
  Real.sqrt (1-δ (M+s)) - Real.sqrt ((s:ℝ)/M)*Real.sqrt (1+δ M)
lemma srUp {A : srMat n m} {d : ℝ} {T : srF m} {x : srV m}
    (hr : srRIP A S d) (hs : T.card ≤ S) (hx : srOn x T) :
    ‖A x‖ ≤ Real.sqrt (1+d)*‖x‖ := by
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,
    Real.sq_sqrt (by linarith [hr.1])]
  exact (hr.2 T hs x hx).2
lemma srLo {A : srMat n m} {d : ℝ} {T : srF m} {x : srV m}
    (hr : srRIP A S d) (hs : T.card ≤ S) (hx : srOn x T) :
    Real.sqrt (1-d)*‖x‖ ≤ ‖A x‖ := by
  by_cases h : 0 ≤ 1-d
  · rw [←sq_le_sq₀ (by positivity) (norm_nonneg _),mul_pow,Real.sq_sqrt h]
    exact (hr.2 T hs x hx).1
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h),zero_mul]
    exact norm_nonneg _
def claim_24 : Prop := ∀ (n m M : ℕ) (A : srMat n m) (δ : ℕ → ℝ)
    (h : srV m) (T : srF m) (f : Fin m → ℕ), srLeast A δ → 0 < M → srSort h Tᶜ f →
  let u := srCut h (srHead T f M)
  let v := fun j => srTail h T f M j
  let r := ∑ j ∈ range m, A (v j)
  ‖A h‖ = ‖A u+r‖ ∧ ‖A u‖-‖r‖ ≤ ‖A u+r‖ ∧
    ‖A u‖-(∑ j ∈ range m, ‖A (v j)‖) ≤ ‖A u‖-‖r‖ ∧
    Real.sqrt (1-δ (M+T.card))*‖u‖ - Real.sqrt (1+δ M)*srSum h T f M ≤
      ‖A u‖-(∑ j ∈ range m, ‖A (v j)‖)
theorem prove_claim_24 : claim_24 := by
  intro n m M A δ h T f hd hm hs u v r
  have ha := srLo (srRIPAt hd _) (srHeadSize hs hm) (srCutOn h _)
  have hb : (∑ j ∈ range m, ‖A (v j)‖) ≤ Real.sqrt (1+δ M)*srSum h T f M := by
    rw [srSum,mul_sum]
    exact sum_le_sum fun j _ =>
      srUp (srRIPAt hd M) (srBlockLe hs hm (j+1)) (srCutOn h _)
  refine ⟨?_,?_,sub_le_sub_left (norm_sum_le _ _) _,sub_le_sub ha hb⟩
  · exact congrArg norm (show A h = A u+r by
      calc
        _ = A (u + ∑ j ∈ range m, v j) := congrArg A (srSplit hs M)
        _ = _ := by rw [map_add,map_sum])
  · have h := norm_sub_le (A u+r) r
    rw [add_sub_cancel_right] at h
    linarith
lemma srLowerEstimate {A : srMat n m} {δ : ℕ → ℝ} {h : srV m}
    {T : srF m} {f : Fin m → ℕ} (hd : srLeast A δ) (hm : 0 < M) (hs : srSort h Tᶜ f) :
    Real.sqrt (1-δ (M+T.card))*‖srCut h (srHead T f M)‖ -
      Real.sqrt (1+δ M)*srSum h T f M ≤ ‖A h‖ := by
  obtain ⟨ha,hb,hc,hf⟩ := prove_claim_24 n m M A δ h T f hd hm hs
  exact (hf.trans (hc.trans hb)).trans_eq ha.symm
def claim_26 : Prop := ∀ (n m M : ℕ) (A : srMat n m) (δ : ℕ → ℝ)
    (h : srV m) (T : srF m) (f : Fin m → ℕ), srLeast A δ → 0 < M → srSort h Tᶜ f →
  srL h Tᶜ ≤ srL h T → srC δ T.card M * ‖srCut h (srHead T f M)‖ ≤ ‖A h‖
theorem prove_claim_26 : claim_26 := by
  intro n m M A δ h T f hd hm hs hc
  have hm' := (prove_claim_25 m M h T f hm hs hc).trans
    (mul_le_mul_of_nonneg_left (srCutMono h (show T ⊆ srHead T f M from subset_union_left))
      (Real.sqrt_nonneg _))
  have hb := mul_le_mul_of_nonneg_left hm' (Real.sqrt_nonneg (1+δ M))
  unfold srRho at hb
  unfold srC
  linarith [srLowerEstimate hd hm hs]
def claim_27 : Prop := ∀ (n m M : ℕ) (A : srMat n m) (δ : ℕ → ℝ)
    (h : srV m) (T : srF m) (f : Fin m → ℕ) (ε : ℝ), srLeast A δ → 0 < M →
    srSort h Tᶜ f → srL h Tᶜ ≤ srL h T → ‖A h‖ ≤ 2*ε → 0 < srC δ T.card M →
  let a := Real.sqrt (1+srRho T M)
  let u := srCut h (srHead T f M)
  let C := srC δ T.card M
  ‖h‖ ≤ a*‖u‖ ∧ a*‖u‖ ≤ a/C*‖A h‖ ∧ a/C*‖A h‖ ≤ 2*a/C*ε
theorem prove_claim_27 : claim_27 := by
  intro n m M A δ h T f ε hd hm hs hc he hp a u C
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hC : 0 < C := hp
  refine ⟨?_,?_,?_⟩
  · unfold a
    rw [←sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _)),mul_pow,
      Real.sq_sqrt (by unfold srRho; positivity)]
    exact (prove_claim_23 m M h T f hm hs hc).2
  · have hh := prove_claim_26 n m M A δ h T f hd hm hs hc
    rw [div_mul_eq_mul_div,le_div_iff₀ hC]
    exact (show a*‖u‖*C = a*(C*‖u‖) by ring).trans_le (mul_le_mul_of_nonneg_left hh ha)
  · have hh := mul_le_mul_of_nonneg_left he (div_nonneg ha hC.le)
    exact hh.trans_eq (by ring)
def claim_28 : Prop := ∀ (n m s : ℕ) (A : srMat n m) (δ : ℕ → ℝ), srLeast A δ → 0 < s →
  (δ (4*s) < 1/2 → srStable δ s) ∧ (srStable δ s → 0 < srC δ s (3*s))
theorem prove_claim_28 : claim_28 := by
  intro n m s A δ hd hs
  constructor
  · intro h
    unfold srStable
    linarith [srDeltaMono hd (show 3*s ≤ 4*s by omega)]
  · intro h
    have h3 := (srRIPAt hd (3*s)).1
    unfold srStable at h
    have h4 : 0 ≤ 1-δ (4*s) := by linarith
    have hratio : (s:ℝ)/((3*s:ℕ):ℝ) = 1/3 := by
      push_cast
      have hp : (0:ℝ) < s := by exact_mod_cast hs
      field_simp
    unfold srC
    rw [show 3*s+s = 4*s by omega,hratio,sub_pos,←sq_lt_sq₀ (by positivity) (by positivity),
      mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by linarith),Real.sq_sqrt h4]
    linarith



lemma srApprox {h x : srV m} {T : srF m}
    (hc : srL h Tᶜ ≤ srL h T + 2*srL x Tᶜ) (hp : 0 < T.card) (M : ℕ) :
    srL h Tᶜ/Real.sqrt M ≤ (srL h T + 2*srL x Tᶜ)/Real.sqrt M ∧
    (srL h T + 2*srL x Tᶜ)/Real.sqrt M ≤
      Real.sqrt (srRho T M)*(‖srCut h T‖+2*srEta x T) := by
  refine ⟨div_le_div_of_nonneg_right hc (Real.sqrt_nonneg _),?_⟩
  rw [srRho,Real.sqrt_div (by positivity),div_mul_eq_mul_div,srEta,mul_add,
    mul_left_comm (Real.sqrt _) 2,mul_div_cancel₀ _ (by positivity : Real.sqrt (T.card:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (add_le_add (srCS' h T) le_rfl) (Real.sqrt_nonneg _)
def claim_31 : Prop := ∀ (m M : ℕ) (x h : srV m) (T : srF m) (f : Fin m → ℕ),
  0 < M → 0 < T.card → srSort h Tᶜ f → srL h Tᶜ ≤ srL h T + 2*srL x Tᶜ →
  let H := srHead T f M
  let r := Real.sqrt (srRho T M)
  let η := srEta x T
  ‖srCut h Hᶜ‖ ≤ (srL h T + 2*srL x Tᶜ)/Real.sqrt M ∧
    (srL h T + 2*srL x Tᶜ)/Real.sqrt M ≤ r*(‖srCut h T‖+2*η) ∧
    ‖h‖ ≤ (1+r)*‖srCut h H‖+2*r*η
theorem prove_claim_31 : claim_31 := by
  intro m M x h T f hm hp hs hc H r η
  obtain ⟨h1,h2⟩ := srApprox hc hp M
  have ht := ((srTailBound hs M).trans (srSumBound hs hm)).trans h1
  have hz : ‖h‖ ≤ ‖srCut h H‖+‖srCut h Hᶜ‖ :=
    (congrArg norm (srCutSplit h H).symm).trans_le (norm_add_le _ _)
  have he : r*‖srCut h T‖ ≤ r*‖srCut h H‖ :=
    mul_le_mul_of_nonneg_left (srCutMono h subset_union_left) (Real.sqrt_nonneg _)
  have hu : ‖srCut h Hᶜ‖ ≤ r*(‖srCut h T‖+2*η) := ht.trans h2
  exact ⟨ht,h2,by linarith⟩
def claim_33 : Prop := ∀ (n m M : ℕ) (A : srMat n m) (δ : ℕ → ℝ)
    (x h : srV m) (T : srF m) (f : Fin m → ℕ) (ε : ℝ), srLeast A δ → 0 < M →
    0 < T.card → srSort h Tᶜ f → srL h Tᶜ ≤ srL h T + 2*srL x Tᶜ →
    ‖A h‖ ≤ 2*ε →
  let C := srC δ T.card M
  let r := Real.sqrt (srRho T M)
  let u := srCut h (srHead T f M)
  let η := srEta x T
  C*‖u‖-2*r*Real.sqrt (1+δ M)*η ≤ ‖A h‖ ∧
    (0 < C → ‖u‖ ≤ 2/C*(ε+r*Real.sqrt (1+δ M)*η))
theorem prove_claim_33 : claim_33 := by
  intro n m M A δ x h T f ε hd hm hp hs hc ht C r u η
  have ha := srLowerEstimate hd hm hs
  obtain ⟨h1,h2⟩ := srApprox hc hp M
  have hb : srSum h T f M ≤ r*(‖u‖+2*η) :=
    (((srSumBound hs hm).trans h1).trans h2).trans
      (mul_le_mul_of_nonneg_left (add_le_add (srCutMono h subset_union_left) le_rfl)
        (Real.sqrt_nonneg _))
  have h3 := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (1+δ M))
  have hl : C*‖u‖-2*r*Real.sqrt (1+δ M)*η ≤ ‖A h‖ := by
    unfold C srC
    dsimp only [u,r,srRho] at h3 ⊢
    linarith
  refine ⟨hl,?_⟩
  intro he
  rw [div_mul_eq_mul_div,le_div_iff₀ he]
  linarith


lemma srSeries (M N : ℕ) (hp : 0 < M) :
    (∑ k ∈ Ico M N, 1/((k:ℝ)+1)^2) ≤ 1/(M:ℝ) := by
  by_cases h : M ≤ N
  · suffices (∑ k ∈ Ico M N, 1/((k:ℝ)+1)^2) ≤ 1/(M:ℝ) - 1/(N:ℝ) from
      this.trans (sub_le_self _ (by positivity))
    induction N, h using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn,Nat.cast_succ]
      have hn' : (0:ℝ) < n := by exact_mod_cast hp.trans_le hn
      have hh : 1/((n:ℝ)+1)^2 ≤ 1/n - 1/((n:ℝ)+1) := by
        field_simp
        linarith
      linarith
  · rw [Ico_eq_empty_of_le (le_of_not_ge h),sum_empty]
    positivity

def claim_22 : Prop := ∀ (m M : ℕ) (h : srV m) (T : srF m) (f : Fin m → ℕ),
  0 < M → srSort h Tᶜ f → srL h Tᶜ ≤ srL h T →
  let H := srHead T f M
  ‖srCut h Hᶜ‖^2 ≤ srL h Tᶜ ^ 2 * (∑ k ∈ Ico M m, 1/((k:ℝ)+1)^2) ∧
    srL h Tᶜ ^ 2 * (∑ k ∈ Ico M m, 1/((k:ℝ)+1)^2) ≤ srL h Tᶜ ^ 2 / M ∧
    ‖srCut h Hᶜ‖^2 ≤ srL h T ^ 2 / M ∧ srL h T ^ 2 / M ≤ ‖srCut h T‖^2 * T.card / M
theorem prove_claim_22 : claim_22 := by
  intro m M h T f hm hs hc H
  have hsub : Hᶜ ⊆ Tᶜ := compl_subset_compl.mpr subset_union_left
  have fsub : Hᶜ.image f ⊆ Ico M m := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have hi' := hsub hi
    refine mem_Ico.mpr ⟨?_,(srRankBound hs hi').trans_le (by simpa using card_le_univ Tᶜ)⟩
    by_contra! he
    exact mem_compl.mp hi (mem_union_right _ (mem_filter.mpr ⟨hi',Nat.div_eq_of_lt he⟩))
  have a : ‖srCut h Hᶜ‖^2 ≤ srL h Tᶜ ^ 2 * (∑ k ∈ Ico M m, 1/((k:ℝ)+1)^2) := by
    rw [srCutSq]
    let w := fun k : ℕ => 1/((k:ℝ)+1)^2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (f := w) fsub (fun _ _ _ => by unfold w;positivity)) (sq_nonneg _))
    rw [sum_image (hs.bij.mono hsub),mul_sum]
    refine sum_le_sum fun i hi => ?_
    have b := pow_le_pow_left₀ (abs_nonneg _) (prove_claim_21 m h T f hs i (hsub hi)) 2
    rw [sq_abs,div_pow] at b
    simpa [w,div_eq_mul_inv] using b
  have b := mul_le_mul_of_nonneg_left (srSeries M m hm) (sq_nonneg (srL h Tᶜ))
  rw [mul_one_div] at b
  refine ⟨a,b,(a.trans b).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (srLpos _ _) hc 2) (by positivity)),?_⟩
  rw [mul_comm]
  exact div_le_div_of_nonneg_right (srCS h T) (by positivity)

def claim_32 : Prop := ∀ (n m M : ℕ) (A : srMat n m) (δ : ℕ → ℝ)
    (x h : srV m) (e : srV n) (ε : ℝ) (T : srF m) (f : Fin m → ℕ),
    srLeast A δ → srStable δ T.card → srTrial A x h e ε → srBest x T.card T →
    0 < M → 0 < T.card → srSort h Tᶜ f →
  let H := srHead T f M
  srSum h T f M ≤ srL h Hᶜ/Real.sqrt M ∧
    srL h Hᶜ/Real.sqrt M ≤ Real.sqrt (srRho T M)*(‖srCut h T‖+2*srEta x T)
theorem refute_claim_32 : ¬claim_32 := by
  intro g
  let x : srV 5 := WithLp.toLp 2 fun _ => (1:ℝ)
  let A : srMat 5 5 := LinearMap.id
  let T : srF 5 := {0}
  let f := srRank (-x) Tᶜ
  let H := srHead T f 3
  have hs : srSort (-x) Tᶜ f := srRanking _ _
  have hc : T.card = 1 := by simp [T]
  have hd : srLeast A (fun _ => 0) := by
    intro s
    refine ⟨⟨le_rfl,fun U _ y _ => by simp [A]⟩,?_⟩
    intro d h
    exact h.1
  have ht : srTrial A x (-x) 0 ‖x‖ := by
    refine ⟨by simp,by simp [A],?_⟩
    intro z _
    simpa [srL] using srLpos z univ
  have hx : srBest x T.card T := ⟨rfl,fun _ _ _ _ => le_rfl⟩
  have hh := (g 5 5 3 A (fun _ => 0) x (-x) 0 ‖x‖ T f hd
    (by norm_num [srStable]) ht hx (by decide) (by omega) hs).1
  have htc : Tᶜ.card = 4 := by rw [card_compl,hc];simp
  have hdis : Disjoint T (srBlock Tᶜ f 3 0) := by
    exact disjoint_left.mpr fun i hi hi' => mem_compl.mp (mem_filter.mp hi').1 hi
  have hsize : Hᶜ.card = 1 := by
    unfold H srHead
    rw [card_compl,card_union_of_disjoint hdis,hc,srBlockSize hs (by decide) 0,htc]
    decide
  have hL : srL (-x) Hᶜ = 1 := by simp [srL,x,hsize]
  have hnorm : ‖srTail (-x) T f 3 0‖ = 1 := by
    rw [←sq_eq_sq₀ (norm_nonneg _) (by norm_num),srTail,srCutSq]
    simp [x,srBlockSize hs (show 0 < 3 by decide),htc]
  have hsum : 1 ≤ srSum (-x) T f 3 := by
    rw [←hnorm]
    exact single_le_sum (f := fun j => ‖srTail (-x) T f 3 j‖)
      (fun _ _ => norm_nonneg _) (mem_range.mpr (by decide))
  change _ ≤ srL (-x) Hᶜ/Real.sqrt (3:ℕ) at hh
  have he := hsum.trans hh
  rw [hL,le_div_iff₀ (by positivity),one_mul] at he
  have ht' := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  rw [Real.sq_sqrt (by positivity)] at ht'
  norm_num at ht'

lemma srOrth {u v : srV m} {H B : srF m} (hu : srOn u H) (hv : srOn v B)
    (hd : Disjoint H B) : ⟪u,v⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ H
  · rw [hv i (disjoint_left.mp hd hi),inner_zero_right]
  · rw [hu i hi,inner_zero_left]

lemma srSq (u v : srV m) (a b : ℝ) :
    ‖a • u + b • v‖^2 = a^2 * ‖u‖^2 + 2*a*b*⟪u,v⟫ + b^2*‖v‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  ring

def srGain (δ : ℕ → ℝ) (S : ℕ) (g : ℝ) :=
  (δ (3*S) < 1/2 ∧ g = 1/4) ∨
  (δ S + δ (2*S) + δ (3*S) < 1 ∧ 2*g = 2-2*δ (3*S)-δ S-δ (2*S))

lemma srGainLe {A : srMat n m} {δ : ℕ → ℝ} {g : ℝ} (hd : srLeast A δ)
    (hg : srGain δ S g) : 0 < g ∧ g ≤ 1-δ (2*S) ∧ δ (2*S) ≤ 1 := by
  have ha := srDeltaMono hd (show 2*S ≤ 3*S by omega)
  have hb := srDeltaMono hd (show S ≤ 2*S by omega)
  have hc := (srRIPAt hd S).1
  rcases hg with ⟨ha',hb'⟩|⟨ha',hb'⟩ <;> constructor
    <;> first | linarith | constructor <;> linarith

lemma srCross {A : srMat n m} {δ : ℕ → ℝ} {g : ℝ} (hd : srLeast A δ)
    (hg : srGain δ S g) {u v : srV m} {H B : srF m}
    (hu : srOn u H) (hv : srOn v B) (h1 : H.card ≤ 2*S) (h2 : B.card ≤ S)
    (h3 : Disjoint H B) :
    (g*‖u‖^2 - ‖A u‖^2) * ‖v‖ ≤ ‖u‖ * ⟪A u,A v⟫ := by
  by_cases hz : v = 0
  · simp [hz]
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hz
  have hv' := ((srRIPAt hd S).2 B h2 v hv).2
  have hu' := ((srRIPAt hd (2*S)).2 H h1 u hu).1
  have hl (r : ℝ) :
      (1 - δ (3*S)) * ((r*‖v‖)^2 * ‖u‖^2 + ‖u‖^2*‖v‖^2) ≤
      (r*‖v‖)^2 * ‖A u‖^2 + 2*(r*‖v‖)*‖u‖*⟪A u,A v⟫ + ‖u‖^2*‖A v‖^2 := by
    have he := ((srRIPAt hd (3*S)).2 (H∪B) ((card_union_le _ _).trans (by omega))
      ((r*‖v‖) • u + ‖u‖ • v) (by
        intro i hi
        have hx := hu i (fun h => hi (mem_union_left _ h))
        have hy := hv i (fun h => hi (mem_union_right _ h))
        simp [hx,hy])).1
    rw [map_add,map_smul,map_smul,srSq,srSq,srOrth hu hv h3,mul_zero,add_zero] at he
    exact he
  apply le_of_mul_le_mul_left _ hvp
  have hvb := mul_le_mul_of_nonneg_left hv' (sq_nonneg ‖u‖)
  have hub := mul_le_mul_of_nonneg_left hu' (sq_nonneg ‖v‖)
  have hs : 0 ≤ ‖u‖^2*‖v‖^2 := by positivity
  rcases hg with ⟨h,rfl⟩|⟨_,e⟩
  · have h' := (srDeltaMono hd (show S ≤ 3*S by omega)).trans h.le
    linarith only [hl 2,hvb,mul_le_mul_of_nonneg_right h.le hs,mul_le_mul_of_nonneg_right h' hs]
  · linarith only [hl 1,hvb,hub,congrArg (fun r : ℝ => r*(‖u‖^2*‖v‖^2)) e]

lemma srControl {A : srMat n m} {δ : ℕ → ℝ} {g : ℝ} (hd : srLeast A δ)
    (hg : srGain δ S g) {h : srV m} {T : srF m} {f : Fin m → ℕ} {ε η : ℝ}
    (hs : srSort h Tᶜ f) (hp : 0 < S) (ht : T.card ≤ S)
    (hc : srL h Tᶜ ≤ srL h T + 2*η*Real.sqrt S)
    (hb : ‖A h‖ ≤ 2*ε) (he : 0 ≤ η) :
    g*‖h‖ ≤ 8*ε + (8+2*g)*η := by
  let H := srHead T f S
  let u := srCut h H
  let v := srTail h T f S
  have hu : H.card ≤ 2*S := (srHeadSize hs hp).trans (by omega)
  have hl := ((srRIPAt hd (2*S)).2 H hu u (srCutOn h H)).1
  have ha := ((srRIPAt hd (2*S)).2 H hu u (srCutOn h H)).2
  obtain ⟨hg0,hg1,hg2⟩ := srGainLe hd hg
  have heps : 0 ≤ ε := by linarith [norm_nonneg (A h)]
  have hu' : g*‖u‖^2 ≤ ‖A u‖^2 :=
    (mul_le_mul_of_nonneg_right hg1 (sq_nonneg _)).trans hl
  have hL : srL h T ≤ Real.sqrt S * ‖u‖ := (srCS' h T).trans (mul_le_mul
    (Real.sqrt_le_sqrt (by exact_mod_cast ht)) (srCutMono h subset_union_left)
    (norm_nonneg _) (Real.sqrt_nonneg _))
  have hsum : srSum h T f S ≤ ‖u‖+2*η := by
    refine (srSumBound hs hp).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ht' : ‖h‖ ≤ 2*‖u‖+2*η := by
    have hh := (congrArg norm (srCutSplit h H).symm).trans_le (norm_add_le _ _)
    have hs' : ‖srCut h Hᶜ‖ ≤ ‖u‖ + 2*η := (srTailBound hs S).trans hsum
    dsimp only [u] at hs' ⊢
    linarith
  suffices hle : g*‖u‖ ≤ 4*ε+4*η by
    linarith [mul_le_mul_of_nonneg_left ht' hg0.le]
  by_cases hz : u = 0
  · rw [hz,norm_zero,mul_zero]
    positivity
  have hub : ‖A u‖^2 ≤ 2*‖u‖^2 :=
    ha.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hn : ‖A u‖ ≤ 2*‖u‖ := by
    rw [←sq_le_sq₀ (norm_nonneg _) (by positivity)]
    nlinarith [sq_nonneg ‖u‖]
  let D := g*‖u‖^2 - ‖A u‖^2
  have hcross : D*(‖u‖+2*η) ≤ ‖u‖ * ⟪A u, A h - A u⟫ := by
    refine (mul_le_mul_of_nonpos_left hsum (sub_nonpos.mpr hu')).trans ?_
    have hh : A h - A u = ∑ j ∈ range m, A (v j) := by
      rw [sub_eq_iff_eq_add',←map_sum,←map_add]
      exact congrArg A (srSplit hs S)
    rw [hh,inner_sum,srSum,mul_sum,mul_sum]
    refine sum_le_sum fun j _ => ?_
    exact srCross hd hg (srCutOn h H) (srCutOn h _) hu (srBlockLe hs hp (j+1)) (srHeadDisj S j)
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hcross
  unfold D at hcross
  have hC := mul_le_mul_of_nonneg_left ((real_inner_le_norm (A u) (A h)).trans
    (mul_le_mul hn hb (norm_nonneg _) (by positivity))) (norm_nonneg u)
  apply le_of_mul_le_mul_left _ (show 0 < ‖u‖^2 by exact pow_pos (norm_pos_iff.mpr hz) 2)
  linarith only [hC,hcross,mul_le_mul_of_nonneg_right hub he,
    show 0 ≤ g*‖u‖^2*η by positivity]

lemma srZeroL {x : srV m} (h : srL x univ ≤ 0) : x = 0 := by
  ext i
  have ha : |x i| ≤ srL x univ :=
    single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (mem_univ i)
  exact abs_eq_zero.mp (le_antisymm (ha.trans h) (abs_nonneg _))

lemma srTrialSub {A : srMat n m} {x w : srV m} {e : srV n} {ε : ℝ}
    (he : ‖e‖ ≤ ε) (hw : srP2 A (A x+e) ε w) : srTrial A x (w-x) e ε := by
  refine ⟨he,?_⟩
  rwa [add_sub_cancel]

lemma srSparseControl {A : srMat n m} {x h : srV m} {δ : ℕ → ℝ} {g ε : ℝ}
    (hd : srLeast A δ) (hg : srGain δ S g) (hs : (srSupport x).card ≤ S)
    (hc : srL (x+h) univ ≤ srL x univ) (hb : ‖A h‖ ≤ 2*ε) :
    g*‖h‖ ≤ 8*ε := by
  by_cases hp : 0 < S
  · have hcone := (srConeGeneral hc (srSupport x)).2.2
    rw [srSuppL] at hcone
    have hq := srControl hd hg (srRanking h (srSupport x)ᶜ) hp hs
      (η := 0) (by simpa using hcone) hb le_rfl
    simpa using hq
  · have he : srSupport x = ∅ := card_eq_zero.mp (by omega)
    have hx := srSuppL x
    simp only [he,compl_empty] at hx
    have hx' := srZeroL hx.le
    have hh := srZeroL (hc.trans hx.le)
    rw [hx',zero_add] at hh
    rw [hh,norm_zero,mul_zero]
    linarith [norm_nonneg (A h)]

def claim_1 : Prop := ∃ C : ℝ → ℝ, (∀ d, 0 < C d) ∧
  ∀ (n m S : ℕ) (A : srMat n m) (δ : ℕ → ℝ) (x w : srV m) (e : srV n) (ε : ℝ),
  srLeast A δ → srStable δ S → (srSupport x).card ≤ S → ‖e‖ ≤ ε →
  srP2 A (A x+e) ε w → ‖w-x‖ ≤ C (δ (4*S))*ε
theorem prove_claim_1 : claim_1 := by
  refine ⟨fun _ => 32,fun _ => by norm_num,?_⟩
  intro n m S A δ x w e ε hd hs hsup he hw
  have ht := srTrialSub he hw
  have hg : srGain δ S (1/4) := Or.inl ⟨srDeltaHalf hd hs,rfl⟩
  linarith only [srSparseControl hd hg hsup (srTrialBound ht).2 (srTube ht)]

lemma srRemainder (x : srV m) (T : srF m) : srL (x - srCut x T) univ = srL x Tᶜ := by
  have he := srLSplit (x - srCut x T) T
  rw [←he]
  have h1 : srL (x - srCut x T) T = 0 := by
    exact sum_eq_zero fun i hi => by simp [srCutAt,hi]
  rw [h1,zero_add]
  exact sum_congr rfl fun i hi => by simp [srCutAt,mem_compl.mp hi]

def claim_2 : Prop := ∃ C₁ C₂ : ℝ → ℝ, (∀ d, 0 < C₁ d ∧ 0 < C₂ d) ∧
  ∀ (n m S : ℕ) (A : srMat n m) (δ : ℕ → ℝ) (x w : srV m) (e : srV n) (ε : ℝ)
    (T : srF m), srLeast A δ → srStable δ S → 0 < S → srBest x S T → ‖e‖ ≤ ε →
  srP2 A (A x+e) ε w →
  ‖w-x‖ ≤ C₁ (δ (4*S))*ε + C₂ (δ (4*S))*(srL (x - srCut x T) univ/Real.sqrt S)
theorem prove_claim_2 : claim_2 := by
  refine ⟨fun _ => 32,fun _ => 34,fun _ => by norm_num,?_⟩
  intro n m S A δ x w e ε T hd hs hp hx he hw
  have ht := srTrialSub he hw
  have hg : srGain δ S (1/4) := Or.inl ⟨srDeltaHalf hd hs,rfl⟩
  have hcone := (srConeGeneral (srTrialBound ht).2 T).2.2
  let η := srL x Tᶜ/Real.sqrt S
  have hc : srL (w-x) Tᶜ ≤ srL (w-x) T + 2*η*Real.sqrt S := by
    rw [mul_assoc]
    unfold η
    rwa [div_mul_cancel₀ _ (by positivity : Real.sqrt (S:ℝ) ≠ 0)]
  have hle := srControl hd hg (srRanking (w-x) Tᶜ) hp hx.1.le hc (srTube ht)
    (div_nonneg (srLpos _ _) (Real.sqrt_nonneg _))
  rw [srRemainder]
  unfold η at hle
  linarith only [hle]

lemma srExact {A : srMat n m} {x : srV m} {δ : ℕ → ℝ} {g : ℝ}
    (hd : srLeast A δ) (hg : srGain δ S g) (hs : (srSupport x).card ≤ S) :
    srP1 A (A x) x ∧ ∀ w, srP1 A (A x) w → w = x := by
  have h (w : srV m) (hw : A w = A x) (hl : srL w univ ≤ srL x univ) : w = x := by
    have hb : ‖A (w-x)‖ ≤ 2*(0:ℝ) := by simp [map_sub,hw]
    have he := srSparseControl hd hg hs (by rwa [add_sub_cancel]) hb
    have hp := (srGainLe hd hg).1
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact le_antisymm (le_of_mul_le_mul_left (by simpa using he) hp) (norm_nonneg _)
  refine ⟨⟨rfl,?_⟩,fun w hw => h w hw.1 (hw.2 x rfl)⟩
  intro w hw
  by_contra! he
  exact he.ne (congrArg (fun y => srL y univ) (h w hw he.le))

def claim_4 : Prop := ∀ (n m S : ℕ) (A : srMat n m) (δ : ℕ → ℝ) (x : srV m),
  srLeast A δ → δ S + δ (2*S) + δ (3*S) < 1 → (srSupport x).card ≤ S →
  srP1 A (A x) x ∧ ∀ w, srP1 A (A x) w → w = x
theorem prove_claim_4 : claim_4 := by
  intro n m S A δ x hd hs hx
  have hg : srGain δ S ((2-2*δ (3*S)-δ S-δ (2*S))/2) := Or.inr ⟨hs,by ring⟩
  exact srExact hd hg hx

lemma srNoiseless (A : srMat n m) (x w : srV m) :
    srP2 A (A x) 0 w ↔ srP1 A (A x) w := by
  simp [srP2,srP1,sub_eq_zero]

def claim_5 : Prop := ∀ (n m S : ℕ) (A : srMat n m) (δ : ℕ → ℝ) (x : srV m),
  srLeast A δ → srStable δ S → (srSupport x).card ≤ S →
  srP2 A (A x) 0 x ∧ ∀ w, srP2 A (A x) 0 w → w = x
theorem prove_claim_5 : claim_5 := by
  intro n m S A δ x hd hs hx
  have hg : srGain δ S (1/4) := Or.inl ⟨srDeltaHalf hd hs,rfl⟩
  have he := srExact hd hg hx
  simp only [srNoiseless]; exact he

def srOpt {I : Type} (J : Finset I) (F : srV m → Prop) (f : srV m → I → ℝ)
    (x : srV m) : Prop := F x ∧ ∀ z, F z → ∑ i ∈ J, f x i ≤ ∑ i ∈ J, f z i

def srLift {I : Type} (J : Finset I) (F : srV m → Prop) (C : srV m → I → ℝ → Prop)
    (x : srV m) (u : I → ℝ) : Prop :=
  F x ∧ (∀ i ∈ J, C x i (u i)) ∧
    ∀ z, F z → ∀ v : I → ℝ, (∀ i ∈ J, C z i (v i)) → ∑ i ∈ J, u i ≤ ∑ i ∈ J, v i

lemma srEpi {I : Type} (J : Finset I) (F : srV m → Prop) (f : srV m → I → ℝ)
    (C : srV m → I → ℝ → Prop) (x : srV m) (he : ∀ z i t, C z i t ↔ f z i ≤ t) :
    srOpt J F f x ↔ ∃ u : I → ℝ, srLift J F C x u := by
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨f x,hx,fun i _ => (he _ _ _).mpr le_rfl,?_⟩
    intro z hz v hv
    exact (h z hz).trans (sum_le_sum fun i hi => (he _ _ _).mp (hv i hi))
  · rintro ⟨u,hx,hu,h⟩
    exact ⟨hx,fun z hz => (sum_le_sum fun i hi => (he _ _ _).mp (hu i hi)).trans
      (h z hz (f z) (fun i _ => (he _ _ _).mpr le_rfl))⟩

def claim_3 : Prop := ∀ (n m : ℕ) (A : srMat n m) (y : srV n) (x : srV m),
  srP1 A y x ↔ ∃ u : Fin m → ℝ,
    srLift univ (fun z => A z = y) (fun z i t => -t ≤ z i ∧ z i ≤ t) x u
theorem prove_claim_3 : claim_3 := by
  intro n m A y x
  exact srEpi univ (fun z => A z = y) (fun z i => |z i|)
    (fun z i t => -t ≤ z i ∧ z i ≤ t) x (fun _ _ _ => abs_le.symm)

def claim_52 : Prop := ∀ (n m : ℕ) (A : srMat n m) (y : srV n) (ε : ℝ) (x : srV m),
  srP2 A y ε x ↔ ∃ u : Fin m → ℝ,
    srLift univ (fun z => ‖A z-y‖ ≤ ε) (fun z i t => -t ≤ z i ∧ z i ≤ t) x u
theorem prove_claim_52 : claim_52 := by
  intro n m A y ε x
  exact srEpi univ (fun z => ‖A z-y‖ ≤ ε) (fun z i => |z i|)
    (fun z i t => -t ≤ z i ∧ z i ≤ t) x (fun _ _ _ => abs_le.symm)

abbrev srPixels (m : ℕ) := ℕ → ℕ → (srV m →ₗ[ℝ] ℝ)
noncomputable def srGrad (P : srPixels m) (x : srV m) (p : ℕ × ℕ) : srV 2 :=
  WithLp.toLp 2 ![P (p.1+1) p.2 x - P p.1 p.2 x,P p.1 (p.2+1) x - P p.1 p.2 x]
noncomputable def srMagnitude (P : srPixels m) (x : srV m) (p : ℕ × ℕ) :=
  Real.sqrt ((P (p.1+1) p.2 x - P p.1 p.2 x)^2 + (P p.1 (p.2+1) x - P p.1 p.2 x)^2)

def claim_53 : Prop := ∀ (n m : ℕ) (A : srMat n m) (b : srV n) (ε : ℝ)
    (J : Finset (ℕ × ℕ)) (P : srPixels m) (x : srV m),
  srOpt J (fun z => ‖A z-b‖ ≤ ε) (srMagnitude P) x ↔ ∃ u : ℕ × ℕ → ℝ,
    srLift J (fun z => ‖A z-b‖ ≤ ε)
      (fun z p t => -t ≤ ‖srGrad P z p‖ ∧ ‖srGrad P z p‖ ≤ t) x u
theorem prove_claim_53 : claim_53 := by
  intro n m A b ε J P x
  apply srEpi
  intro z p t
  rw [←abs_le,abs_of_nonneg (norm_nonneg _)]
  have he : ‖srGrad P z p‖ = srMagnitude P z p := by
    rw [←Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    rfl
  rw [he]

abbrev SRV (n : ℕ) := Fin n → ℝ
abbrev SRMat (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ
noncomputable def srN {n : ℕ} (x : SRV n) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖
theorem srNzero {n : ℕ} {z : SRV n} (h : srN z ≤ 0) : z = 0 := by
  have a := norm_le_zero_iff.mp h
  exact congrArg (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp) a
noncomputable def srLS {n s : ℕ} (B : SRMat n s) (y : SRV n) : SRV s :=
  (B.transpose * B)⁻¹.mulVec (B.transpose.mulVec y)
noncomputable def srZeroLift7 {s : ℕ} (k : ℕ) (x : SRV s) : Fin s ⊕ Fin k → ℝ :=
  Sum.elim x (fun _ => 0)
def claim_7 : Prop :=
  ∀ (n s k : ℕ) (B : SRMat n s) (δ : ℝ), δ < 1 →
    (∀ z, (1-δ)*srN z ^ 2 ≤ srN (B.mulVec z)^2) →
    ∀ (x₀ : SRV s) (e : SRV n), IsUnit (B.transpose * B) ∧
    srZeroLift7 k (srLS B (B.mulVec x₀ + e)) - srZeroLift7 k x₀ = srZeroLift7 k (srLS B e)
theorem prove_claim_7 : claim_7 := by
  intro n s k B δ hd h x₀ e
  have hB : LinearMap.ker B.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hv : B.mulVec z = 0 := LinearMap.mem_ker.mp hz
    have hh := h z
    rw [hv,show srN (0 : SRV n) = 0 by simp [srN]] at hh
    change z = 0
    apply srNzero
    by_contra! hh'
    have hpos := mul_pos (sub_pos.mpr hd) (pow_pos hh' 2)
    linarith
  have hi : IsUnit (B.transpose * B) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (B.transpose * B).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self, hB]
  refine ⟨hi,?_⟩
  unfold srLS
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hi), Matrix.one_mulVec]
  funext i
  cases i <;> simp [srZeroLift7]

noncomputable def srDFT (m : ℕ) (i j : Fin m) : ℂ :=
  Complex.exp (((-2 : ℂ) * Real.pi * i.val * j.val / (m:ℂ)) * Complex.I) / (Real.sqrt m : ℂ)
def claim_16 : Prop :=
  ∀ m : ℕ, 0 < m →
    IsGreatest {r : ℝ | ∃ i j : Fin m, r = Real.sqrt m * ‖srDFT m i j‖} 1
theorem prove_claim_16 : claim_16 := by
  intro m hm
  have hx : (0:ℝ) < m := by exact_mod_cast hm
  have h (i j : Fin m) : Real.sqrt m * ‖srDFT m i j‖ = 1 := by
    unfold srDFT
    have he : ((-2 : ℂ) * Real.pi * i.val * j.val / (m:ℂ)) =
        ((((-2 : ℝ)*Real.pi*i.val*j.val/(m:ℝ)):ℝ):ℂ) := by push_cast; rfl
    rw [he, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    field_simp
  refine ⟨⟨⟨0,hm⟩,⟨0,hm⟩,(h _ _).symm⟩,?_⟩
  rintro r ⟨i,j,rfl⟩
  exact le_of_eq (h i j)

def claim_17 : Prop :=
  ∀ (m n : ℕ) (Φ Ψ : SRMat m m) (K : Fin n ↪ Fin m),
    Φ * Φ.transpose = 1 → Ψ * Ψ.transpose = 1 → Ψ.transpose * Ψ = 1 →
    let U := Φ * Ψ.transpose
    let A := U.submatrix K id
    U * U.transpose = 1 ∧
    (∀ x : SRV m, A.mulVec (Ψ.mulVec x) = (Φ.mulVec x) ∘ K) ∧
    (∀ i j, Real.sqrt m * |U i j| = Real.sqrt m * |∑ k, Φ i k * Ψ j k|)
theorem prove_claim_17 : claim_17 := by
  intro m n Φ Ψ K hΦ hΨ hΨ'
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc Φ,
      hΨ', Matrix.mul_one, hΦ]
  · intro x
    have ha : (Φ * Ψ.transpose).mulVec (Ψ.mulVec x) = Φ.mulVec x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hΨ', Matrix.mul_one]
    exact congrArg (fun z : SRV m => z ∘ K) ha
  · intro i j
    rfl

def srColumnSpaceModel8 : Prop :=
  ∀ (n s : ℕ) (B : SRMat n s), 0 < s → ∀ d : ℝ, 0 ≤ d → d < 1 →
    (∀ z, (1-d)*srN z^2 ≤ srN (B.mulVec z)^2 ∧
          srN (B.mulVec z)^2 ≤ (1+d)*srN z^2) →
    let l := Real.sqrt (1-d)
    let u := Real.sqrt (1+d)
    (∀ x₀ z : SRV s,
      let e := B.mulVec z
      let w := srLS B (B.mulVec x₀ + e) - x₀
      l*srN w ≤ srN e ∧ srN e ≤ u*srN w ∧
      l^2*srN w ≤ srN (B.transpose.mulVec e) ∧ srN (B.transpose.mulVec e) ≤ u^2*srN w) ∧
    ∀ (F : SRV n → SRV s) (ε : ℝ), 0 < ε →
      ∃ x : SRV s, ∃ e : SRV n, srN e ≤ ε ∧
        ε/(2*u) ≤ srN (F (B.mulVec x + e) - x)



def srRanked (r C : ℝ) (m : ℕ) (a : ℕ → ℝ) : Prop :=
  (∀ i < m, 0 ≤ a i ∧ a i ≤ C * ((↑(i+1:ℕ)):ℝ) ^ (-r)) ∧
  (∀ i j, i ≤ j → j < m → a j ≤ a i)

def claim_9 : Prop :=
  ∀ r C : ℝ, 1 < r → 0 ≤ C → ∃ K : ℝ, 0 < K ∧ ∀ (m S : ℕ) (a : ℕ → ℝ),
    0 < S → S ≤ m → srRanked r C m a →
    (∑ i ∈ Finset.Ico S m, a i) / Real.sqrt S ≤ K * (S:ℝ)^(-r+1/2)
def claim_10 : Prop :=
  ∀ r C : ℝ, 1 < r → 0 ≤ C → ∃ K : ℝ, 0 < K ∧ ∀ (m S : ℕ) (a : ℕ → ℝ),
    0 < S → S ≤ m → srRanked r C m a →
    Real.sqrt (∑ i ∈ Finset.Ico S m, (a i)^2) ≤ K * (S:ℝ)^(-r+1/2)

theorem srTailCompress {r C : ℝ} {m S : ℕ} {a : ℕ → ℝ}
    (hr : 1 < r) (hC : 0 ≤ C) (hp : 0 < S) (hm : S ≤ m)
    (ha : ∀ i < m, a i ≤ C * (↑(i+1:ℕ):ℝ)^(-r)) :
    (∑ i ∈ Finset.Ico S m, a i) ≤ (C/(r-1)) * (S:ℝ)^(-r+1) := by
  have hS : (0:ℝ) < S := by exact_mod_cast hp
  have hsm : (S:ℝ) ≤ m := by exact_mod_cast hm
  have hc : 0 < r - 1 := by linarith
  have ht : AntitoneOn (fun x : ℝ => x^(-r)) (Set.Icc (S:ℝ) m) := by
    intro x hx y _ h
    exact Real.rpow_le_rpow_of_nonpos (hS.trans_le hx.1) h (by linarith)
  have h := ht.sum_le_integral_Ico hm
  rw [integral_rpow (Or.inr ⟨by linarith,by rw [Set.uIcc_of_le hsm]; exact fun a => hS.not_ge a.1⟩)] at h
  calc
    _ ≤ ∑ i ∈ Finset.Ico S m, C * (↑(i+1:ℕ):ℝ) ^ (-r) :=
      Finset.sum_le_sum fun i hi => ha i (Finset.mem_Ico.mp hi).2
    _ = C * ∑ i ∈ Finset.Ico S m, (↑(i+1:ℕ):ℝ)^(-r) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (((m:ℝ)^(-r+1) - (S:ℝ)^(-r+1))/(-r+1)) := mul_le_mul_of_nonneg_left h hC
    _ = C/(r-1)*((S:ℝ)^(-r+1) - (m:ℝ)^(-r+1)) := by
      rw [show -r+1 = -(r-1) by ring, div_neg]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

theorem prove_claim_9 : claim_9 := by
  intro r C hr hC
  have hx : 0 < r - 1 := by linarith
  refine ⟨C/(r-1)+1, by positivity, ?_⟩
  intro m S a hp hm ha
  have hS : (0:ℝ) < S := by exact_mod_cast hp
  have h := srTailCompress (a:=a) hr hC hp hm (fun i hi => (ha.1 i hi).2)
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hS)).mpr
  rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hS, show -r+1/2+(1/2:ℝ) = -r+1 by ring]
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

theorem prove_claim_10 : claim_10 := by
  intro r C hr hC
  have hh : 1 < r*2 := by linarith
  have hx : 0 < r*2-1 := by linarith
  refine ⟨Real.sqrt (C^2/(r*2-1)+1), by positivity, ?_⟩
  intro m S a hp hm ha
  have hS : (0:ℝ) < S := by exact_mod_cast hp
  have h := srTailCompress (a:=fun i => (a i)^2) hh (sq_nonneg C) hp hm (by
    intro i hi
    have g := pow_le_pow_left₀ (ha.1 i hi).1 (ha.1 i hi).2 2
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)] at g
    simpa [neg_mul] using g)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hS.le,
      show (-r+1/2) * (↑(2:ℕ):ℝ) = -(r*2)+1 by norm_num; ring]
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))



noncomputable def srDomainSingular {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :=
  Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i)

def claim_6 : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin n) (Fin m) ℝ), 2*n < m →
    ∃ k : ℕ, k = (Finset.univ.filter fun i => srDomainSingular A i = 0).card ∧
      m - n ≤ k ∧ m < 2*k

theorem prove_claim_6 : claim_6 := by
  classical
  intro m n A h
  let G := A.conjTranspose * A
  have hp : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let e := hp.isHermitian.eigenvalues
  let p : Fin m → Prop := fun i => e i ≠ 0
  have hG : G.rank = Fintype.card {i // p i} := hp.isHermitian.rank_eq_card_non_zero_eigs
  have hcols : G.rank ≤ n := by
    change (A.conjTranspose * A).rank ≤ n
    rw [Matrix.rank_conjTranspose_mul_self]
    simpa using Matrix.rank_le_card_height A
  have hs (i : Fin m) : srDomainSingular A i = 0 ↔ ¬p i := by
    change Real.sqrt (e i) = 0 ↔ ¬(e i ≠ 0)
    rw [not_ne_iff]
    constructor
    · intro hz
      have hsq := Real.sq_sqrt (hp.eigenvalues_nonneg i)
      change (Real.sqrt (e i))^2 = e i at hsq
      rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0)] at hsq
      exact hsq.symm
    · intro hz;rw [hz,Real.sqrt_zero]
  let k := (Finset.univ.filter fun i => srDomainSingular A i = 0).card
  have he : k = m - G.rank := by
    dsimp [k]
    simp_rw [hs]
    rw [← Fintype.card_subtype, Fintype.card_subtype_compl, ← hG, Fintype.card_fin]
  refine ⟨k,rfl,?_,?_⟩ <;> omega





noncomputable def srPower (i : ℕ) : ℝ := ((i:ℝ)+1)^((-10:ℝ)/9)
noncomputable def srSig (π : Equiv.Perm (Fin 1024)) (s : Fin 1024 → ℝ)
    (i : Fin 1024) : ℝ := s i * (5.819 * srPower (π i).val)
def srLiteral38 : Prop :=
  ∀ (π : Equiv.Perm (Fin 1024)) (s : Fin 1024 → ℝ),
    (∀ i, s i = -1 ∨ s i = 1) →
    Real.sqrt (∑ i : Fin 1024, (srSig π s i)^2) = Real.sqrt 50

theorem srOne (i a : ℕ) (h : 100000000 ^ 9 ≤ a^9 * (i+1)^20) :
    srPower i ^ 2 ≤ (a:ℝ)/100000000 := by
  have hi : (0:ℝ) < (i:ℝ)+1 := by positivity
  have ha : (100000000:ℝ) ^ 9 ≤ (a:ℝ)^9 * ((i:ℝ)+1)^20 := by exact_mod_cast h
  apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by positivity)
  unfold srPower
  rw [← pow_mul, ← Real.rpow_mul_natCast hi.le,
      show (-10:ℝ)/9 * ((↑(2*9:ℕ)):ℝ) = -(↑(20:ℕ):ℝ) by norm_num,
      Real.rpow_neg hi.le, Real.rpow_natCast, div_pow]
  rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  simpa using ha

def srOk : ℕ → List ℕ → Bool
  | 0, [] => true
  | n+1, a::l => decide (100000000^9 ≤ a^9 * (n+1)^20) && srOk n l
  | _, _ => false

theorem srPowerSum (n : ℕ) (l : List ℕ) (h : srOk n l = true) :
    (∑ i ∈ Finset.range n, srPower i ^ 2) ≤ (l.sum:ℝ) / 100000000 := by
  induction n generalizing l with
  | zero => rw [Finset.range_zero,Finset.sum_empty]; positivity
  | succ n ih =>
    cases l with
    | nil => simp [srOk] at h
    | cons a l =>
      simp only [srOk, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [Finset.sum_range_succ, List.sum_cons, Nat.cast_add, add_div, add_comm ((a:ℝ) / _)]
      exact add_le_add (ih l h.2) (srOne n a h.1)

theorem srNormRef (l : List ℕ) (hl : srOk 1024 l = true)
    (hs : l.sum * 5819^2 < 50*100000000*1000^2) : ¬ srLiteral38 := by
  intro h
  have hh := h (Equiv.refl _) (fun _ => 1) (fun _ => Or.inr rfl)
  have sq := congrArg (fun x : ℝ => x^2) hh
  simp only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 50), srSig, Equiv.refl_apply, one_mul, mul_pow, ← Finset.mul_sum] at sq
  rw [Real.sq_sqrt (by positivity)] at sq
  have hc := srPowerSum 1024 l hl
  rw [← Fin.sum_univ_eq_sum_range] at hc
  have ht : (l.sum:ℝ) * 5819^2 < 50*100000000*1000^2 := by exact_mod_cast hs
  linarith only [hc,ht,sq]


def srCaps : List ℕ := [
21,21,21,21,21,21,21,21,21,21,21,21,21,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,
22,22,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,24,24,24,24,24,24,24,24,24,24,24,
24,24,24,24,24,24,24,24,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,26,26,26,26,26,26,26,
26,26,26,26,26,26,26,26,26,26,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,28,28,28,28,28,28,28,
28,28,28,28,28,28,28,28,29,29,29,29,29,29,29,29,29,29,29,29,29,29,30,30,30,30,30,30,30,30,30,30,
30,30,30,31,31,31,31,31,31,31,31,31,31,31,31,31,32,32,32,32,32,32,32,32,32,32,32,32,33,33,33,33,
33,33,33,33,33,33,33,34,34,34,34,34,34,34,34,34,34,34,35,35,35,35,35,35,35,35,35,35,35,36,36,36,
36,36,36,36,36,36,36,37,37,37,37,37,37,37,37,37,37,38,38,38,38,38,38,38,38,38,39,39,39,39,39,39,
39,39,39,40,40,40,40,40,40,40,40,40,41,41,41,41,41,41,41,41,42,42,42,42,42,42,42,42,43,43,43,43,
43,43,43,43,44,44,44,44,44,44,44,45,45,45,45,45,45,45,45,46,46,46,46,46,46,46,47,47,47,47,47,47,
47,48,48,48,48,48,48,49,49,49,49,49,49,49,50,50,50,50,50,50,51,51,51,51,51,51,52,52,52,52,52,52,
53,53,53,53,53,53,54,54,54,54,54,55,55,55,55,55,55,56,56,56,56,56,57,57,57,57,57,58,58,58,58,58,
59,59,59,59,59,60,60,60,60,60,61,61,61,61,62,62,62,62,62,63,63,63,63,64,64,64,64,64,65,65,65,65,
66,66,66,66,67,67,67,67,68,68,68,68,69,69,69,69,70,70,70,70,71,71,71,71,72,72,72,73,73,73,73,74,
74,74,74,75,75,75,76,76,76,77,77,77,77,78,78,78,79,79,79,80,80,80,81,81,81,82,82,82,83,83,83,84,
84,84,85,85,85,86,86,86,87,87,87,88,88,88,89,89,90,90,90,91,91,91,92,92,93,93,93,94,94,95,95,95,
96,96,97,97,98,98,98,99,99,100,100,101,101,101,102,102,103,103,104,104,105,105,106,106,107,107,108,108,109,109,110,110,
111,111,112,112,113,113,114,114,115,115,116,116,117,117,118,119,119,120,120,121,121,122,123,123,124,124,125,126,126,127,128,128,
129,129,130,131,131,132,133,133,134,135,135,136,137,137,138,139,140,140,141,142,143,143,144,145,146,146,147,148,149,149,150,151,
152,153,153,154,155,156,157,158,158,159,160,161,162,163,164,165,166,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,
181,182,183,184,185,187,188,189,190,191,192,193,194,196,197,198,199,200,202,203,204,205,207,208,209,210,212,213,214,216,217,218,
220,221,223,224,225,227,228,230,231,233,234,236,237,239,240,242,244,245,247,249,250,252,254,255,257,259,261,262,264,266,268,270,
272,273,275,277,279,281,283,285,287,289,291,293,296,298,300,302,304,306,309,311,313,316,318,320,323,325,328,330,333,335,338,340,
343,346,348,351,354,357,359,362,365,368,371,374,377,380,383,386,389,393,396,399,402,406,409,413,416,420,423,427,430,434,438,442,
445,449,453,457,461,465,470,474,478,482,487,491,496,500,505,509,514,519,524,529,534,539,544,549,554,560,565,571,576,582,588,593,
599,605,611,617,624,630,636,643,650,656,663,670,677,684,692,699,706,714,722,730,738,746,754,762,771,779,788,797,806,815,825,834,
844,854,864,874,884,895,905,916,927,939,950,962,974,986,998,1011,1024,1037,1050,1064,1077,1091,1106,1120,1135,1150,1166,1182,1198,1214,1231,1248,
1265,1283,1301,1319,1338,1358,1377,1397,1418,1439,1460,1482,1504,1527,1550,1574,1599,1624,1649,1675,1702,1729,1757,1786,1815,1845,1876,1907,1940,1973,2007,2041,
2077,2113,2151,2189,2229,2269,2311,2353,2397,2442,2488,2536,2585,2635,2686,2740,2794,2850,2908,2968,3029,3093,3158,3225,3294,3366,3440,3516,3594,3675,3759,3846,
3936,4028,4124,4223,4326,4432,4542,4657,4775,4898,5025,5158,5295,5438,5586,5741,5901,6069,6243,6424,6614,6811,7018,7233,7458,7693,7940,8198,8468,8751,9049,9361,
9689,10034,10397,10780,11183,11609,12058,12534,13036,13569,14134,14733,15370,16048,16770,17540,18362,19241,20183,21194,22279,23447,24705,26064,27534,29128,30859,32743,34798,37046,39511,42221,
45209,48514,52181,56264,60827,65947,71716,78247,85677,94176,103954,115275,128477,143988,162370,184362,210950,243481,283824,334635,399779,485059,599485,757637,984314,1324355,1865414,2797264,4592921,8704234,21431100,100000000]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1000000 in
theorem srLiteralCounter38 : ¬ srLiteral38 := by
  apply srNormRef srCaps
  · decide +kernel
  · decide +kernel
theorem srOneLow38 (i a : ℕ) (h : a^9 * (i+1)^20 ≤ 100000000 ^ 9) :
    (a:ℝ)/100000000 ≤ srPower i ^ 2 := by
  have hi : (0:ℝ) < (i:ℝ)+1 := by positivity
  have ha : (a:ℝ)^9 * ((i:ℝ)+1)^20 ≤ (100000000:ℝ)^9 := by exact_mod_cast h
  apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by positivity)
  unfold srPower
  rw [← pow_mul, ← Real.rpow_mul_natCast hi.le,
      show (-10:ℝ)/9 * ((↑(2*9:ℕ)):ℝ) = -(↑(20:ℕ):ℝ) by norm_num,
      Real.rpow_neg hi.le, Real.rpow_natCast, div_pow]
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact ha

def srOkLow38 : ℕ → List ℕ → Bool
  | 0, [] => true
  | n+1, a::l => decide (a^9 * (n+1)^20 ≤ 100000000^9) && srOkLow38 n l
  | _, _ => false

theorem srPowerSumLow38 (n : ℕ) (l : List ℕ) (h : srOkLow38 n l = true) :
    (l.sum:ℝ) / 100000000 ≤ (∑ i ∈ Finset.range n, srPower i ^ 2) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons a l => simp [srOkLow38] at h
  | succ n ih =>
    cases l with
    | nil => simp [srOkLow38] at h
    | cons a l =>
      simp only [srOkLow38, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [Finset.sum_range_succ, List.sum_cons, Nat.cast_add, add_div, add_comm ((a:ℝ) / _)]
      exact add_le_add (ih l h.2) (srOneLow38 n a h.1)

noncomputable def srNormBase38 : ℝ := ∑ i : Fin 1024, (srPower i.val)^2
def srFloor38 : List ℕ := srCaps.map (fun i => i-1)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1000000 in
theorem srSumEnclosure38 :
    (147654/100000:ℝ) ≤ srNormBase38 ∧ srNormBase38 ≤ 147657/100000 := by
  have hl := srPowerSumLow38 1024 srFloor38 (by decide +kernel)
  have hu := srPowerSum 1024 srCaps (by decide +kernel)
  rw [← Fin.sum_univ_eq_sum_range] at hl hu
  unfold srNormBase38
  have hi : srCaps.sum * 1000 ≤ 147657000000 := by decide +kernel
  have hl' : (147654000000:ℝ) ≤ (srFloor38.sum:ℝ) * 1000 := by
    exact_mod_cast (show 147654000000 ≤ srFloor38.sum * 1000 by decide +kernel)
  have hu' : (srCaps.sum:ℝ) * 1000 ≤ 147657000000 := by exact_mod_cast hi
  exact ⟨by linarith only [hl,hl'],by linarith only [hu,hu']⟩

def claim_38 : Prop :=
  ∃ c : ℝ, (5.8185:ℝ) ≤ c ∧ c < 5.8195 ∧
    ∀ (π : Equiv.Perm (Fin 1024)) (s : Fin 1024 → ℝ),
    (∀ i, s i = -1 ∨ s i = 1) →
    Real.sqrt (∑ i : Fin 1024, (s i * (c * srPower (π i).val))^2) = Real.sqrt 50

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1500000 in
theorem prove_claim_38 : claim_38 := by
  obtain ⟨hl,hu⟩ := srSumEnclosure38
  let S := srNormBase38
  have hs : 0 < S := lt_of_lt_of_le (by norm_num : (0:ℝ)<147654/100000) hl
  let c := Real.sqrt (50/S)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have sq : c^2 = 50/S := Real.sq_sqrt (by positivity)
  have sqL : (5.8185:ℝ)^2 ≤ c^2 := by
    rw [sq,le_div_iff₀ hs]
    change (5.8185:ℝ)^2 * S ≤ 50
    change (5.8185:ℝ)^2 * srNormBase38 ≤ 50
    linarith only [hu]
  have sqU : c^2 < (5.8195:ℝ)^2 := by
    rw [sq,div_lt_iff₀ hs]
    change (50:ℝ) < (5.8195:ℝ)^2 * S
    change (50:ℝ) < (5.8195:ℝ)^2 * srNormBase38
    linarith only [hl]
  refine ⟨c,(sq_le_sq₀ (by norm_num) hc).mp sqL,(sq_lt_sq₀ hc (by norm_num)).mp sqU,?_⟩
  intro π s h
  congr 1
  have hh (i : Fin 1024) : (s i)^2 = 1 := by rcases h i with z|z <;> rw [z] <;> norm_num
  simp_rw [mul_pow,hh,one_mul,← Finset.mul_sum]
  rw [Equiv.sum_comp π (fun i => (srPower i.val)^2)]
  change c^2 * S = 50
  rw [sq,div_mul_cancel₀ _ hs.ne']




open Matrix Finset
open scoped BigOperators

noncomputable def srPhasePos (m : ℕ) (a b : Fin m) : ℝ :=
  2 * Real.pi * a.val * b.val / m

noncomputable def srCosF (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b => Real.cos (srPhasePos m a b)

noncomputable def srSinF (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b => Real.sin (srPhasePos m a b)

noncomputable def srFFTCore42 {m : ℕ} (x : Fin m → ℂ) (a : Fin m) :=
  ∑ b, x b * (⟨Real.cos (srPhasePos m a b), -Real.sin (srPhasePos m a b)⟩ : ℂ)

noncomputable def srIDFTCore {m : ℕ} (x : Fin m → ℂ) (a : Fin m) :=
  ∑ b, x b * (⟨Real.cos (srPhasePos m a b), Real.sin (srPhasePos m a b)⟩ : ℂ)

noncomputable def srRows {m n : ℕ} (sense : Fin n → Bool) (f : Fin n → Fin m)
    (a : Fin n → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i k => if f i = k then a i else 0

noncomputable def srPermutation {m : ℕ} (e : Equiv.Perm (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if e i = j then 1 else 0

noncomputable def srFourierSample {m n : ℕ} (s : Fin n → Bool) (f : Fin n → Fin m)
    (a : Fin n → ℝ) (e : Equiv.Perm (Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  let Rc := srRows s f (fun i => if s i then a i else 0)
  let Rs := srRows s f (fun i => if s i then 0 else a i)
  (Rc * srCosF m + Rs * srSinF m) * srPermutation e

noncomputable def srRealDFT {m : ℕ} (x : Fin m → ℝ) (a : Fin m) : ℂ :=
  srFFTCore42 (fun k => (x k : ℂ)) a

lemma srSumRe {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi h => simp [Finset.sum_insert hi,Complex.add_re,h]

lemma srSumIm {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi h => simp [Finset.sum_insert hi,Complex.add_im,h]

lemma srDFTreal {m : ℕ} (x : Fin m → ℝ) (a : Fin m) :
    (srRealDFT x a).re = (srCosF m).mulVec x a := by
  simp [srRealDFT,srFFTCore42,srCosF,Matrix.mulVec,dotProduct,srSumRe,Complex.mul_re,mul_comm]

lemma srDFTimag {m : ℕ} (x : Fin m → ℝ) (a : Fin m) :
    -(srRealDFT x a).im = (srSinF m).mulVec x a := by
  simp [srRealDFT,srFFTCore42,srSinF,Matrix.mulVec,dotProduct,srSumIm,Complex.mul_im, mul_neg,
    Finset.sum_neg_distrib,mul_comm]

lemma srIDFTadj {m : ℕ} (c s : Fin m → ℝ) (i : Fin m) :
    (srIDFTCore (fun j => (⟨c j,-s j⟩ : ℂ)) i).re =
      ((srCosF m).transpose.mulVec c + (srSinF m).transpose.mulVec s) i := by
  unfold srIDFTCore
  rw [srSumRe]
  have h (j : Fin m) : srPhasePos m i j = srPhasePos m j i := by unfold srPhasePos;ring
  simp only [h,Matrix.mulVec,dotProduct,Matrix.transpose_apply,srSinF,srCosF,Complex.mul_re,
    Matrix.of_apply,Pi.add_apply,neg_mul,sub_neg_eq_add,Finset.sum_add_distrib]
  simp_rw [mul_comm]

def claim_42 : Prop :=
  ∀ (m n : ℕ) (s : Fin n → Bool) (f : Fin n → Fin m) (a : Fin n → ℝ)
    (e : Equiv.Perm (Fin m)) (x : Fin m → ℝ) (y : Fin n → ℝ),
    let P := srPermutation e
    let Rc := srRows s f (fun i => if s i then a i else 0)
    let Rs := srRows s f (fun i => if s i then 0 else a i)
    let A := srFourierSample s f a e
    let D := srRealDFT (P.mulVec x)
    A.mulVec x = Rc.mulVec (fun i => (D i).re) + Rs.mulVec (fun i => -(D i).im) ∧
    A.transpose.mulVec y = P.transpose.mulVec
      (fun i => (srIDFTCore (fun j =>
        (⟨Rc.transpose.mulVec y j, -Rs.transpose.mulVec y j⟩ : ℂ)) i).re)

theorem prove_claim_42 : claim_42 := by
  intro m n s f a e x y P Rc Rs A D
  have hD₁ : (fun i => (D i).re) = (srCosF m).mulVec (P.mulVec x) :=
    funext (srDFTreal _)
  have hD₂ : (fun i => -(D i).im) = (srSinF m).mulVec (P.mulVec x) :=
    funext (srDFTimag _)
  have ha : A = (Rc * srCosF m + Rs * srSinF m) * P := rfl
  constructor
  · rw [hD₁,hD₂,ha,← mulVec_mulVec,add_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  · have hx :
        (fun i => (srIDFTCore (fun j => (⟨Rc.transpose.mulVec y j, -Rs.transpose.mulVec y j⟩ : ℂ)) i).re) =
          (srCosF m).transpose.mulVec (Rc.transpose.mulVec y) +
            (srSinF m).transpose.mulVec (Rs.transpose.mulVec y) :=
        funext (srIDFTadj _ _)
    rw [hx,ha,Matrix.transpose_mul,← mulVec_mulVec,Matrix.transpose_add,add_mulVec,
      Matrix.transpose_mul,Matrix.transpose_mul,← mulVec_mulVec,← mulVec_mulVec]



open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable def srUniformNoise (q : ℝ) : Measure ℝ :=
  (ENNReal.ofReal q)⁻¹ • volume.restrict (Ioc (-q/2) (q/2))

noncomputable def srRoundSum {Ω : Type} (n : ℕ) (X : Fin n → Ω → ℝ) (w : Ω) :=
  ∑ i, (X i w)^2

open ProbabilityTheory

noncomputable def srQuantizationThreshold (n : ℕ) (q : ℝ) :=
  n*q^2/12 + 2*Real.sqrt n*q^2/(6*Real.sqrt 5)

def claim_44 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (q : ℝ), 0 < q → ∀ X : Fin n → Ω → ℝ,
    (∀ i, Measurable (X i) ∧ Measure.map (X i) μ = srUniformNoise q) →
    iIndepFun X μ →
    let Y := srRoundSum n X
    (∫ w, Y w ∂μ) = n*q^2/12 ∧
    Real.sqrt (variance Y μ) = Real.sqrt n*q^2/(6*Real.sqrt 5) ∧
    ∃ ε ≥ (0 : ℝ), ε^2 = n*q^2/12 + 2*Real.sqrt n*q^2/(6*Real.sqrt 5)

lemma srQuantUniformPower (q : ℝ) (hq : 0 < q) (k : ℕ) :
    (∫ x, x^k ∂srUniformNoise q) =
      q⁻¹ * ((q/2)^(k+1) - (-q/2)^(k+1))/(k+1) := by
  rw [srUniformNoise, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hq.le,
    ← intervalIntegral.integral_of_le (by linarith : (-q/2 : ℝ) ≤ q/2), integral_pow]
  simp only [smul_eq_mul]
  ring

theorem prove_claim_44 : claim_44 := by
  intro Ω _ μ _ n q hq X hX hind
  let Z : Fin n → Ω → ℝ := fun i w => (X i w)^2
  have hm (i : Fin n) (k : ℕ) :
      (∫ w, (X i w)^k ∂μ) = ∫ x, x^k ∂srUniformNoise q := by
    rw [← (hX i).2]
    exact (integral_map (hX i).1.aemeasurable
      ((continuous_id.pow k).aestronglyMeasurable)).symm
  have hm₂ (i : Fin n) : (∫ w, Z i w ∂μ) = q^2/12 := by
    change (∫ w, (X i w)^2 ∂μ) = q^2/12
    rw [hm, srQuantUniformPower _ hq]
    field_simp [ne_of_gt hq] <;> ring
  have hm₄ (i : Fin n) : (∫ w, (Z i w)^2 ∂μ) = q^4/80 := by
    change (∫ w, ((X i w)^2)^2 ∂μ) = q^4/80
    simp_rw [← pow_mul]
    rw [hm, srQuantUniformPower _ hq]
    field_simp [ne_of_gt hq] <;> ring
  have hZ (i : Fin n) : MemLp (Z i) 2 μ := by
    apply MemLp.of_bound ((hX i).1.pow_const 2).aestronglyMeasurable ((q/2)^2)
    have hx : ∀ᵐ x ∂Measure.map (X i) μ, x ∈ Ioc (-q/2) (q/2) := by
      rw [(hX i).2, srUniformNoise]
      exact Measure.ae_smul_measure_le _ (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [(ae_map_iff (hX i).1.aemeasurable measurableSet_Ioc).1 hx] with w hw
    have habs : |X i w| ≤ q/2 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
    change ‖(X i w)^2‖ ≤ (q/2)^2
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) habs _
  have hZi (i : Fin n) : variance (Z i) μ = q^4/180 := by
    rw [variance_eq_sub (hZ i), hm₂]
    change (∫ w, (Z i w)^2 ∂μ) - (q^2/12)^2 = q^4/180
    rw [hm₄]
    ring
  have hmean : (∫ w, srRoundSum n X w ∂μ) = n*q^2/12 := by
    change (∫ w, ∑ i, Z i w ∂μ) = n*q^2/12
    rw [integral_finsetSum _ (fun i _ => MemLp.integrable (by norm_num) (hZ i))]
    simp_rw [hm₂]
    simp [mul_div_assoc]
  have hvar : variance (srRoundSum n X) μ = n*q^4/180 := by
    have hsum : srRoundSum n X = ∑ i, Z i := by
      funext w
      simp [srRoundSum, Z, Finset.sum_apply]
    rw [hsum, IndepFun.variance_sum (fun i _ => hZ i)]
    · simp_rw [hZi]
      simp [mul_div_assoc]
    · intro i _ j _ hij
      exact (hind.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  refine ⟨hmean, ?_, ⟨Real.sqrt (srQuantizationThreshold n q), Real.sqrt_nonneg _, ?_⟩⟩
  · rw [hvar]
    have h5 : (0:ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ n), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    ring
  · exact Real.sq_sqrt (by unfold srQuantizationThreshold; positivity)

lemma srUnitUnif : srUniformNoise 1 = volume.restrict (Ioc (-(1/2) : ℝ) (1/2)) := by
  simp [srUniformNoise,neg_div]
lemma srUnitMass : IsProbabilityMeasure (srUniformNoise 1) where
  measure_univ := by rw [srUnitUnif,Measure.restrict_apply_univ,Real.volume_Ioc];norm_num
lemma srUnifMoment (k : ℕ) :
    (∫ x, x^k ∂srUniformNoise 1) =
    ((1/2:ℝ)^(k+1) - (-(1/2):ℝ)^(k+1))/(k+1) := by
  rw [srUnitUnif,← intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2)]
  exact integral_pow k

def srMarginalOnly44 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ n (q : ℝ), 0 < q → ∀ X : Fin n → Ω → ℝ,
    (∀ i, Measurable (X i) ∧ Measure.map (X i) μ = srUniformNoise q) →
    let Y := srRoundSum n X
    (∫ w, Y w ∂μ) = n*q^2/12 ∧
      Real.sqrt (∫ w, (Y w - n*q^2/12)^2 ∂μ) = Real.sqrt n*q^2/(6*Real.sqrt 5)

theorem srRefuteMarginalOnly44 : ¬ srMarginalOnly44 := by
  intro h
  let X : Fin 2 → ℝ → ℝ := fun _ => id
  have hX (i : Fin 2) : Measurable (X i) ∧ Measure.map (X i) (srUniformNoise 1) = srUniformNoise 1 := by
    exact ⟨measurable_id,Measure.map_id⟩
  have he := (h ℝ (srUniformNoise 1) srUnitMass 2 1 (by norm_num) X hX).2
  have hY (x : ℝ) : srRoundSum 2 X x = 2*x^2 := by
    simp [srRoundSum,X]
  norm_num only [Nat.cast_ofNat,one_pow,mul_one] at he
  simp_rw [hY] at he
  have hI (k : ℕ) : Integrable (fun x : ℝ => x^k) (srUniformNoise 1) := by
    rw [srUnitUnif]
    change IntegrableOn (fun x : ℝ => x^k) (Ioc (-(1/2) : ℝ) (1/2)) volume
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2)]
    exact (continuous_id.pow k).intervalIntegrable _ _
  have hpoly (x : ℝ) : (2*x^2-1/6)^2 = 4*x^4 - (2/3)*x^2 + 1/36 := by ring
  letI := srUnitMass
  have hi : (∫ x, (2*x^2-1/6)^2 ∂srUniformNoise 1) = 1/45 := by
    simp_rw [hpoly]
    let f : ℝ → ℝ := fun w => 4*w^4
    let g : ℝ → ℝ := fun w => (2/3)*w^2
    have hf : Integrable f (srUniformNoise 1) := (hI 4).const_mul 4
    have hg : Integrable g (srUniformNoise 1) := (hI 2).const_mul (2/3)
    change (∫ x, (f-g) x + (1/36 : ℝ) ∂srUniformNoise 1) = 1/45
    rw [integral_add (hf.sub hg) (integrable_const _)]
    have hsub : (∫ x, (f-g) x ∂srUniformNoise 1) =
        (∫ x, f x ∂srUniformNoise 1) - (∫ x, g x ∂srUniformNoise 1) := by
      simpa only [Pi.sub_apply] using integral_sub hf hg
    rw [hsub]
    unfold f g
    rw [integral_const_mul,integral_const_mul,srUnifMoment 4,srUnifMoment 2,integral_const]
    norm_num [measureReal_def]
  rw [hi] at he
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hh : (Real.sqrt (1/45))^2 = 1/45 := Real.sq_sqrt (by norm_num)
  have hc := congrArg (fun r : ℝ => r^2) he
  simp only [div_pow,mul_pow,hh,h2,h5] at hc
  norm_num at hc


theorem srVarianceWithCov44 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (X : Fin n → Ω → ℝ) (q : ℝ)
    (hi : ∀ i j, Integrable (fun w => ((X i w)^2-q^2/12)*((X j w)^2-q^2/12)) μ)
    (hd : ∀ i, (∫ w, ((X i w)^2-q^2/12)*((X i w)^2-q^2/12) ∂μ) = q^4/180)
    (ho : ∀ i j, i ≠ j →
      (∫ w, ((X i w)^2-q^2/12)*((X j w)^2-q^2/12) ∂μ) = 0) :
    (∫ w, (srRoundSum n X w - n*q^2/12)^2 ∂μ) = n*q^4/180 := by
  classical
  let Z := fun (i : Fin n) (w : Ω) => (X i w)^2-q^2/12
  have hs (w : Ω) : srRoundSum n X w - n*q^2/12 = ∑ i, Z i w := by
    unfold srRoundSum Z
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const,nsmul_eq_mul,mul_div_assoc]
  simp_rw [hs,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum]
  · have hterm (i : Fin n) :
        (∫ w, ∑ x, Z i w * Z x w ∂μ) = q^4/180 := by
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      rw [Finset.sum_eq_single i (fun j _ h => ho i j h.symm) (by simp)]
      exact hd i
    simp_rw [hterm]
    simp [nsmul_eq_mul,mul_div_assoc]
  · intro i _
    exact integrable_finsetSum _ fun j _ => hi i j



-- Rows below are printed PDF entries in table order. All stored numbers are exact rationals.
def srTable1 : List (List ℚ) :=
  [[0.01, 0.02, 0.05, 0.1, 0.2, 0.5],
   [0.19, 0.37, 0.93, 1.87, 3.74, 9.34],
   [0.25, 0.49, 1.33, 2.55, 4.67, 6.61]]
def srTable2 : List (List ℚ) :=
  [[0.01, 0.02, 0.05, 0.1, 0.2, 0.5],
   [0.19, 0.37, 0.93, 1.87, 3.74, 9.34],
   [0.69, 0.76, 1.03, 1.36, 2.03, 3.20]]
def srTable3 : List (List ℚ) :=
  [[0.0789, 0.0824], [0.0798, 0.0827], [0.1303, 0.1323], [0.0837, 0.0843]]

def srTable01 (row : List ℕ) : List (List ℚ) :=
  [[1,2,5,10,20,50].map (fun i : ℕ => (i:ℚ)/100),
   [19,37,93,187,374,934].map (fun i : ℕ => (i:ℚ)/100),
   row.map (fun i : ℕ => (i:ℚ)/100)]

def claim_46 : Prop := srTable1 = srTable01 [25,49,133,255,467,661]
def claim_47 : Prop := srTable2 = srTable01 [69,76,103,136,203,320]
def claim_48 : Prop :=
  srTable3 = [[789,824],[798,827],[1303,1323],[837,843]].map
    (fun row : List ℕ => row.map fun i => (i:ℚ)/10000)
theorem prove_claim_46 : claim_46 := by
  unfold claim_46
  decide +kernel
theorem prove_claim_47 : claim_47 := by
  unfold claim_47
  decide +kernel
theorem prove_claim_48 : claim_48 := by
  unfold claim_48
  decide +kernel

-- Highest printed noise level in the 1D experiments.
def claim_57 : Prop :=
  (srTable1[2]!)[5]! < (srTable1[1]!)[5]! ∧
  (srTable2[2]!)[5]! < (srTable2[1]!)[5]!
theorem prove_claim_57 : claim_57 := by
  unfold claim_57
  decide +kernel

-- Both reported experiments use the same observations for each pair of reconstructions.
def claim_60 : Prop :=
  ∀ j : Fin 2, (srTable3[3]!)[j.val]! < (srTable3[2]!)[j.val]!
theorem prove_claim_60 : claim_60 := by
  intro j
  fin_cases j <;> decide +kernel

theorem srObservedGaps :
    (srTable3[2]!)[0]! - ((srTable3[0]!)[0]! + (0.050:ℚ)) = 0.0014 ∧
    (srTable3[2]!)[1]! - ((srTable3[0]!)[1]! + (0.050:ℚ)) = -0.0001 ∧
    (srTable3[1]!)[1]! - (srTable3[0]!)[1]! = 0.0003 := by decide +kernel

-- ECMA TR/112-2 gives 4.7 decimal gigabytes for single-layer DVD media.
def claim_40 : Prop :=
  256 * 256 = (65536:ℕ) ∧
  let bytes := (25000:ℕ)*65536*8
  |(bytes:ℝ) / 1000000000 - 13.1| < 0.05

theorem prove_claim_40 : claim_40 := by
  norm_num [claim_40, abs_of_nonneg]


-- Direct independent arithmetic checks on the stated choice of noise radii.
noncomputable def srNormalRadius (n : ℕ) (σ : ℝ) := σ * Real.sqrt (n+2*Real.sqrt (2*n))

lemma srNormal300 :
    (1868/100:ℝ) ≤ Real.sqrt (300+2*Real.sqrt 600) ∧
    Real.sqrt (300+2*Real.sqrt 600) < 1869/100 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 600 by norm_num)
  have h' := Real.sqrt_nonneg 600
  have h0 : (2449/100:ℝ) ≤ Real.sqrt 600 :=
    (sq_le_sq₀ (by norm_num) h').mp (by rw [h]; norm_num)
  have h1 : Real.sqrt 600 < (245/10:ℝ) :=
    (sq_lt_sq₀ h' (by norm_num)).mp (by rw [h]; norm_num)
  have hh : (0:ℝ) ≤ 300+2*Real.sqrt 600 := by linarith
  have hs := Real.sqrt_nonneg (300+2*Real.sqrt 600)
  constructor
  · apply (sq_le_sq₀ (by norm_num) hs).mp
    rw [Real.sq_sqrt hh]
    linarith
  · apply (sq_lt_sq₀ hs (by norm_num)).mp
    rw [Real.sq_sqrt hh]
    linarith

theorem srWhiteNormAndThreshold :
    (7905/100000:ℝ) ≤ (5/10000:ℝ) * Real.sqrt 25000 ∧
    (5/10000:ℝ) * Real.sqrt 25000 < 7915/100000 ∧
    (7975/100000:ℝ) ≤ srNormalRadius 25000 (5/10000) ∧
    srNormalRadius 25000 (5/10000) < 7985/100000 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 25000 by norm_num)
  have hp := Real.sqrt_nonneg 25000
  have a : (15811/100:ℝ) ≤ Real.sqrt 25000 :=
    (sq_le_sq₀ (by norm_num) hp).mp (by rw [h];norm_num)
  have b : Real.sqrt 25000 < (15812/100:ℝ) :=
    (sq_lt_sq₀ hp (by norm_num)).mp (by rw [h];norm_num)
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 50000 by norm_num)
  have hp := Real.sqrt_nonneg 50000
  have c : (22360/100:ℝ) ≤ Real.sqrt 50000 :=
    (sq_le_sq₀ (by norm_num) hp).mp (by rw [h];norm_num)
  have d : Real.sqrt 50000 < (22361/100:ℝ) :=
    (sq_lt_sq₀ hp (by norm_num)).mp (by rw [h];norm_num)
  have hz : (0:ℝ) ≤ 25000+2*Real.sqrt 50000 := by linarith
  have hs := Real.sqrt_nonneg (25000+2*Real.sqrt 50000)
  have lower : (15950/100:ℝ) ≤ Real.sqrt (25000+2*Real.sqrt 50000) :=
    (sq_le_sq₀ (by norm_num) hs).mp (by rw [Real.sq_sqrt hz];linarith)
  have upper : Real.sqrt (25000+2*Real.sqrt 50000) < (15970/100:ℝ) :=
    (sq_lt_sq₀ hs (by norm_num)).mp (by rw [Real.sq_sqrt hz];linarith)
  unfold srNormalRadius
  norm_num only [Nat.cast_ofNat] at *
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩


-- Worst ratio among the displayed ten-run means (each sigma column).
def claim_37 : Prop := ∀ j : Fin 6,
  (srTable1[2]!)[j.val]! < 2*(srTable1[1]!)[j.val]!
theorem prove_claim_37 : claim_37 := by
  intro j
  fin_cases j <;> decide +kernel

def claim_43 : Prop :=
    (7905/100000:ℝ) ≤ (5/10000:ℝ) * Real.sqrt 25000 ∧
    (5/10000:ℝ) * Real.sqrt 25000 < 7915/100000 ∧
    (7975/100000:ℝ) ≤ srNormalRadius 25000 (5/10000) ∧
    srNormalRadius 25000 (5/10000) < 7985/100000 ∧
    (srTable3[1]!)[0]! = 0.0798 ∧ (srTable3[2]!)[0]! = 0.1303

theorem prove_claim_43 : claim_43 :=
  ⟨srWhiteNormAndThreshold.1,srWhiteNormAndThreshold.2.1,
    srWhiteNormAndThreshold.2.2.1,srWhiteNormAndThreshold.2.2.2,
    by decide +kernel,by decide +kernel⟩

def srBoatsRasters50 : List (ℕ × ℕ × ℕ) := [(256,256,8),(256,256,8),(256,256,8)]
def claim_50 : Prop :=
  (∀ p ∈ srBoatsRasters50, p.1 = 256 ∧ p.2.1 = 256) ∧
  ∀ j : Fin 2, (srTable3[3]!)[j.val]! < (srTable3[0]!)[j.val]! + (0.050:ℚ)
theorem prove_claim_50 : claim_50 := by
  constructor
  · intro p h
    have hp : p = (256,256,8) := by simpa [srBoatsRasters50] using h
    simp [hp]
  · intro j
    fin_cases j <;> decide +kernel

def claim_58 : Prop :=
    |(srTable3[2]!)[0]! - ((srTable3[0]!)[0]! + (0.050:ℚ))| = 0.0014 ∧
    |(srTable3[2]!)[1]! - ((srTable3[0]!)[1]! + (0.050:ℚ))| = 0.0001
theorem prove_claim_58 : claim_58 := by
  unfold claim_58
  decide +kernel

def claim_59 : Prop :=
    (srTable3[0]!)[1]! < (srTable3[1]!)[1]! ∧
    (srTable3[1]!)[1]! - (srTable3[0]!)[1]! = (0.0003:ℚ)
theorem prove_claim_59 : claim_59 := by
  unfold claim_59
  decide +kernel

def srFig2Ordinate49 : List Int := [
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 581, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 581, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 581, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 581, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 581, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 4423, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 4423, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 4423, 2502, 2502,
  2502, 2502, 581, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 581, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 581, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 581, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 581, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 581, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 581, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 581, 581, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 581, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 581, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 4423, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502,
  2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 2502, 581, 2502,
  2502, 4423, 581, 2502]

def srFig2Y49 : List Int := srFig2Ordinate49.map (fun y => (2502-y)/1921)

def claim_49 : Prop :=
  srFig2Ordinate49.all (fun y => y == 581 || y == 2502 || y == 4423) = true ∧
  srFig2Y49.length = 1024 ∧ (srFig2Y49.filter (fun v => v != 0)).length = 50 ∧
  srFig2Y49.all (fun v => v == -1 || v == 0 || v == 1) = true
theorem prove_claim_49 : claim_49 := by
  unfold claim_49
  decide +kernel


def srRounded2 (x r : ℝ) : Prop := r - 1/200 ≤ x ∧ x < r + 1/200

noncomputable def srNoiseDenom (d : ℝ) :=
  Real.sqrt (1-d) - Real.sqrt ((1+d)/3)
noncomputable def srSparseConst (d : ℝ) :=
  (2 * Real.sqrt (4/3)) / srNoiseDenom d
noncomputable def srNoiseConst (d : ℝ) :=
  2 * (1 + Real.sqrt (1/3)) / srNoiseDenom d
noncomputable def srTailConst (d : ℝ) :=
  srNoiseConst d * Real.sqrt ((1+d)/3) + 2 * Real.sqrt (1/3)

lemma srSqrtBand {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : a^2 ≤ c) (hu : c < b^2) :
    a ≤ Real.sqrt c ∧ Real.sqrt c < b := by
  have hc : 0 ≤ c := (sq_nonneg a).trans hl
  have h := Real.sq_sqrt hc
  have hs := Real.sqrt_nonneg c
  constructor
  · exact (sq_le_sq₀ ha hs).mp (by rwa [h])
  · exact (sq_lt_sq₀ hs hb).mp (by rwa [h])

lemma srSqrt20 : (894427/1000000:ℝ) ≤ Real.sqrt (1-1/5) ∧
    Real.sqrt (1-1/5) < (894428/1000000:ℝ) :=
  srSqrtBand (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma srOther20 : (632455/1000000:ℝ) ≤ Real.sqrt ((1+1/5)/3) ∧
    Real.sqrt ((1+1/5)/3) < (632456/1000000:ℝ) :=
  srSqrtBand (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma srSqrt25 : (866025/1000000:ℝ) ≤ Real.sqrt (1-1/4) ∧
    Real.sqrt (1-1/4) < (866026/1000000:ℝ) :=
  srSqrtBand (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma srOther25 : (645497/1000000:ℝ) ≤ Real.sqrt ((1+1/4)/3) ∧
    Real.sqrt ((1+1/4)/3) < (645498/1000000:ℝ) :=
  srSqrtBand (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma srSqrt4Third : (1154700/1000000:ℝ) ≤ Real.sqrt (4/3) ∧
    Real.sqrt (4/3) < (1154701/1000000:ℝ) :=
  srSqrtBand (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma srSqrtThird : (577350/1000000:ℝ) ≤ Real.sqrt (1/3) ∧
    Real.sqrt (1/3) < (577351/1000000:ℝ) :=
  srSqrtBand (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def srBoundCoeff55 (b c : ℝ) :=
  (2 * Real.sqrt (4/3)) / (Real.sqrt (1-c) - Real.sqrt ((1+b)/3))

def claim_55 : Prop :=
  (∀ b c : ℝ, 0 ≤ b → b+3*c < 2 → 0 < Real.sqrt (1-c)-Real.sqrt ((1+b)/3)) ∧
  (∀ b c q : ℝ, b ≤ c → c ≤ q → 0 ≤ b → q < 1/2 →
    srBoundCoeff55 b c ≤ srSparseConst q) ∧
  (∀ b c : ℝ, 0 ≤ b → b ≤ c → c < 1/2 → 0 < Real.sqrt (1-c) - Real.sqrt ((1+b)/3)) ∧
  srRounded2 (srSparseConst (1/5)) (8.82:ℝ) ∧
  srRounded2 (srSparseConst (1/4)) (10.47:ℝ)

theorem prove_claim_55 : claim_55 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b c hb hw
    exact sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  · intro b c q hbc hc hb hq
    have h0 : 0 < srNoiseDenom q := by
      unfold srNoiseDenom
      exact sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith) (by linarith))
    have h1 : srNoiseDenom q ≤ Real.sqrt (1-c) - Real.sqrt ((1+b)/3) := by
      unfold srNoiseDenom
      exact sub_le_sub (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
    unfold srSparseConst srBoundCoeff55
    exact div_le_div_of_nonneg_left (by positivity) h0 h1
  · intro b c hb hbc hc
    exact sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  · obtain ⟨h0,h1⟩ := srSqrt20
    obtain ⟨h2,h3⟩ := srOther20
    obtain ⟨h4,h5⟩ := srSqrt4Third
    have hp : 0 < srNoiseDenom (1/5) := by unfold srNoiseDenom;linarith
    unfold srRounded2 srSparseConst
    constructor
    · apply (le_div_iff₀ hp).2
      unfold srNoiseDenom
      linarith
    · apply (div_lt_iff₀ hp).2
      unfold srNoiseDenom
      linarith
  · obtain ⟨h0,h1⟩ := srSqrt25
    obtain ⟨h2,h3⟩ := srOther25
    obtain ⟨h4,h5⟩ := srSqrt4Third
    have hp : 0 < srNoiseDenom (1/4) := by unfold srNoiseDenom;linarith
    unfold srRounded2 srSparseConst
    constructor
    · apply (le_div_iff₀ hp).2
      unfold srNoiseDenom
      linarith
    · apply (div_lt_iff₀ hp).2
      unfold srNoiseDenom
      linarith

def claim_56 : Prop :=
  srRounded2 (srNoiseConst (1/5)) (12.04:ℝ) ∧
  srRounded2 (srNoiseConst (1/5)) (8.77:ℝ)

theorem refute_claim_56 : ¬ claim_56 := by
  intro h
  rcases h with ⟨⟨h₁,_⟩,⟨_,h₂⟩⟩
  linarith

lemma srNoise20 : (120420/10000:ℝ) ≤ srNoiseConst (1/5) ∧
    srNoiseConst (1/5) < (120423/10000:ℝ) := by
  obtain ⟨h0,h1⟩ := srSqrt20
  obtain ⟨h2,h3⟩ := srOther20
  obtain ⟨h4,h5⟩ := srSqrtThird
  have hp : 0 < srNoiseDenom (1/5) := by unfold srNoiseDenom;linarith
  unfold srNoiseConst
  constructor
  · apply (le_div_iff₀ hp).2
    unfold srNoiseDenom
    linarith
  · apply (div_lt_iff₀ hp).2
    unfold srNoiseDenom
    linarith

theorem srNumberReadback56 :
    srRounded2 (srNoiseConst (1/5)) (12.04:ℝ) ∧
    srRounded2 (srTailConst (1/5)) (8.77:ℝ) := by
  obtain ⟨h0,h1⟩ := srNoise20
  obtain ⟨h2,h3⟩ := srOther20
  obtain ⟨h4,h5⟩ := srSqrtThird
  refine ⟨⟨by linarith,by linarith⟩,⟨?_,?_⟩⟩
  · have h := mul_le_mul h0 h2 (by norm_num) (lt_of_lt_of_le (by norm_num : (0:ℝ)<120420/10000) h0).le
    unfold srTailConst
    linarith
  · have h := mul_le_mul h1.le h3.le (Real.sqrt_nonneg _) (by norm_num)
    unfold srTailConst
    linarith





open Finset MeasureTheory
open scoped BigOperators ENNReal NNReal

noncomputable def srEnNorm {K : Type} [RCLike K] {m : ℕ} (x : Fin m → K) : ℝ :=
  (∑ i, ‖x i‖^2)
def srEnRIP {K : Type} [RCLike K] {m n : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (k : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ T : Finset (Fin m), T.card ≤ k → ∀ x : Fin m → K,
    (∀ j ∉ T, x j = 0) →
    (1-δ)*srEnNorm x ≤ srEnNorm (A.mulVec x) ∧ srEnNorm (A.mulVec x) ≤ (1+δ)*srEnNorm x

def srEnStable {K : Type} [RCLike K] {m n : ℕ} (A : Matrix (Fin n) (Fin m) K) (S : ℕ) : Prop :=
  ∃ d e, srEnRIP A (3*S) d ∧ srEnRIP A (4*S) e ∧ d+3*e < 2

def srEnFailure {K : Type} [RCLike K] {m n S : ℕ} :
    Set (Matrix (Fin n) (Fin m) K) := {A | ¬ srEnStable A S}

def srGaussianEntry (n : ℕ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  ∀ t : ℝ, Integrable (fun x => Real.exp (t*x)) μ ∧
    (∫ x, Real.exp (t*x) ∂μ) = Real.exp (t^2/(2*n))

instance srMatrixMeasurable (n m : ℕ) : MeasurableSpace (Matrix (Fin n) (Fin m) ℝ) :=
  (inferInstance : MeasurableSpace (Fin n → Fin m → ℝ))

noncomputable def srProductSample (n m : ℕ) (μ : Measure ℝ) :
    Measure (Matrix (Fin n) (Fin m) ℝ) :=
  (Measure.pi (fun _ => Measure.pi (fun _ => μ)) : Measure (Fin n → Fin m → ℝ))

noncomputable def srBinaryEntry (n : ℕ) : Measure ℝ :=
  (1/2:ℝ≥0∞) • Measure.dirac (Real.sqrt n)⁻¹ +
    (1/2:ℝ≥0∞) • Measure.dirac (-(Real.sqrt n)⁻¹)
noncomputable def srBinaryMatrix (n m : ℕ) :
    Measure (Matrix (Fin n) (Fin m) ℝ) :=
  srProductSample n m (srBinaryEntry n)

-- The sparse, underdetermined regime of the sampling discussion in Section 1.3.
def srEnIID (law : ∀ n m, Measure (Matrix (Fin n) (Fin m) ℝ)) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ M : ℕ,
    ∀ n m S : ℕ, 0 < n → M ≤ m → n < m → (n:ℝ) ≤ ρ*m → 0 < S → S ≤ m →
     (S:ℝ) ≤ C*n/Real.log ((m:ℝ)/n) →
     law n m (srEnFailure (m:=m) (n:=n) (S:=S)) ≤ ENNReal.ofReal (D*(m:ℝ)^(-η))

def claim_12 : Prop :=
  ∀ μ : ℕ → Measure ℝ, (∀ n, 0 < n → srGaussianEntry n (μ n)) →
    srEnIID (fun n m => srProductSample n m (μ n))
def claim_13 : Prop := srEnIID srBinaryMatrix

noncomputable def srEnDFT (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of (fun j k => Complex.exp ((-2*Real.pi*j.val*k.val/m : ℝ) * Complex.I) /
    (Real.sqrt m : ℂ))

def srEnOrthonormal {K : Type} [RCLike K] {m : ℕ} (U : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ i j, (∑ k, star (U k i) * U k j) = if i = j then 1 else 0

def srEnRealFourier {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  srEnOrthonormal U ∧
  ∀ i, ∃ (f : Fin m) (c : ℝ),
    (∀ j, U i j = c*Real.cos (2*Real.pi*f.val*j.val/m)) ∨
    (∀ j, U i j = c*Real.sin (2*Real.pi*f.val*j.val/m))

noncomputable def srEnCoherence {K : Type} [RCLike K] {m : ℕ} (U : Matrix (Fin m) (Fin m) K) : ℝ :=
  Real.sqrt m * (Finset.univ.sup fun p : Fin m × Fin m => ‖U p.1 p.2‖₊)

noncomputable def srEnSelection {K : Type} [RCLike K] {m : ℕ} (U : Matrix (Fin m) (Fin m) K)
    (R : Finset (Fin m)) : Matrix R (Fin m) K :=
  Matrix.of (fun i j =>
    (↑((Real.sqrt (∑ k ∈ R, ‖U k j‖^2))⁻¹) : K) * U i.val j)

def srEnRowOK {K : Type} [RCLike K] {m : ℕ} (U : Matrix (Fin m) (Fin m) K)
    (R : Finset (Fin m)) (S : ℕ) : Prop :=
  ∀ h : Fin R.card ≃ R, srEnStable (Matrix.of (fun i j => srEnSelection U R (h i) j)) S

noncomputable def srEnBadFrac {K : Type} [RCLike K] {m : ℕ} (U : Matrix (Fin m) (Fin m) K)
    (n S : ℕ) : ℝ := by
  classical
  let combos := (univ : Finset (Fin m)).powersetCard n
  exact ((combos.filter fun R => ¬ srEnRowOK U R S).card : ℝ) / combos.card

def claim_14 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ M : ℕ,
    ∀ m n S : ℕ, 1 < m → M ≤ m → 0 < n → n ≤ m → 0 < S → S ≤ m →
      (S:ℝ) ≤ C*n/(Real.log m)^6 →
      srEnBadFrac (srEnDFT m) n S ≤ D*(m:ℝ)^(-η) ∧
      ∀ U : Matrix (Fin m) (Fin m) ℝ, srEnRealFourier U →
        srEnBadFrac U n S ≤ D*(m:ℝ)^(-η)

def claim_15 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ M : ℕ,
    ∀ (K : Type) [RCLike K] (m n S : ℕ), 1 < m → M ≤ m → 0 < n → n ≤ m → 0 < S → S ≤ m →
    ∀ U : Matrix (Fin m) (Fin m) K, srEnOrthonormal U →
      let μ := srEnCoherence U
      0 < μ → (S:ℝ) ≤ C*(1/μ^2)*n/(Real.log m)^6 →
      srEnBadFrac U n S ≤ D*(m:ℝ)^(-η)


noncomputable def srGaussianSquares35 (n : ℕ) (σ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (σ*x i)^2

noncomputable def srChiSquare35 (n : ℕ) (ν : Measure ℝ) : Measure ℝ :=
  Measure.map (srGaussianSquares35 n 1) (Measure.pi (fun _ => ν))

def claim_35 : Prop :=
  ∀ n > 0, ∀ ν : Measure ℝ, srGaussianEntry 1 ν → ∀ σ : ℝ, 0 < σ →
    let μ := Measure.pi (fun _ : Fin n => ν)
    let Y := srGaussianSquares35 n σ
    let c := σ^2*n
    let s := σ^2*Real.sqrt (2*n)
    Measure.map Y μ = Measure.map (fun z => σ^2*z) (srChiSquare35 n ν) ∧
    (∫ x, Y x ∂μ) = c ∧
    Real.sqrt (∫ x, (Y x-c)^2 ∂μ) = s ∧
    ∀ lam : ℝ, 2 ≤ lam → μ {x | c+lam*s < Y x} ≤ ENNReal.ofReal (1/lam^2)


noncomputable def srVertex20 (a : ℝ) : srV 2 :=
  WithLp.toLp 2 (fun i => if i.val = 0 then 0 else a)

def srDiamond20 (a : ℝ) : Set (srV 2) :=
  {x | |x 0| + |x 1| ≤ a}

def srDownCone20 (a : ℝ) : Set (srV 2) :=
  {x | |x 0| ≤ a-x 1}

def srTube20 (a ε : ℝ) (A : srMat 1 2) : Set (srV 2) :=
  {x | ‖A (x - srVertex20 a)‖ ≤ 2*ε}

def claim_20 : Prop :=
  ∀ a > (0:ℝ), ∀ (A : srMat 1 2) (ε : ℝ), 0 ≤ ε →
    let v := srVertex20 a
    v ∈ srDiamond20 a ∧
    (∀ x ∈ srDiamond20 a, ∀ y ∈ srDiamond20 a,
      (x+y) 1 / 2 = a → x = v ∧ y = v) ∧
    (∀ x, x ∈ srTube20 a ε A ∩ srDownCone20 a ↔
      ‖A (x-v)‖ ≤ 2*ε ∧ |x 0| ≤ a-x 1) ∧
    ∀ C > (0:ℝ), (∀ z ∈ srDownCone20 a, ‖z-v‖ ≤ C*‖A (z-v)‖) →
      ∀ x ∈ srTube20 a ε A ∩ srDownCone20 a, ‖x-v‖ ≤ 2*C*ε

theorem prove_claim_20 : claim_20 := by
  intro a ha A ε he v
  refine ⟨?_,?_,fun _ => Iff.rfl,?_⟩
  · simp [v,srVertex20,srDiamond20,abs_of_pos ha]
  · intro x hx y hy hv
    change |x 0| + |x 1| ≤ a at hx
    change |y 0| + |y 1| ≤ a at hy
    rw [PiLp.add_apply] at hv
    have hax : x 1 ≤ a := by linarith [abs_nonneg (x 0),le_abs_self (x 1)]
    have hay : y 1 ≤ a := by linarith [abs_nonneg (y 0),le_abs_self (y 1)]
    have h1 : x 1 = a := by linarith
    have h2 : y 1 = a := by linarith
    have hx0 : x 0 = 0 := by have := abs_nonneg (x 0);apply abs_eq_zero.mp;linarith [le_abs_self (x 1)]
    have hy0 : y 0 = 0 := by have := abs_nonneg (y 0);apply abs_eq_zero.mp;linarith [le_abs_self (y 1)]
    constructor <;> ext i <;> fin_cases i <;> simp [v,srVertex20,h1,h2,hx0,hy0]
  · rintro C hC control x ⟨ht,hd⟩
    have h := (control x hd).trans (mul_le_mul_of_nonneg_left ht hC.le)
    calc ‖x-v‖ ≤ C*(2*ε) := h
      _ = 2*C*ε := by ring



open Matrix Finset

noncomputable def srSmall34 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then 1 else 7/25)
                       else (if j = 0 then 0 else 24/25)

lemma srQuad34 (x : Fin 2 → ℝ) :
    srEnNorm (srSmall34.mulVec x) = srEnNorm x + (14/25)*x 0*x 1 := by
  simp [srSmall34,srEnNorm,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  ring

noncomputable def srDelta34 (s : ℕ) : ℝ :=
  if s ≤ 1 then 0 else 7/25

lemma srRIP34 (s : ℕ) : IsLeast {d | srEnRIP srSmall34 s d} (srDelta34 s) := by
  classical
  constructor
  · refine ⟨by unfold srDelta34;split <;> norm_num,?_⟩
    intro T hT x hx
    rw [srQuad34]
    by_cases hs : s ≤ 1
    · rw [srDelta34,if_pos hs]
      have he : x 0 * x 1 = 0 := by
        by_contra hn
        have h0 : (0:Fin 2) ∈ T := by by_contra! hn';exact hn (by simp [hx _ hn'])
        have h1 : (1:Fin 2) ∈ T := by by_contra! hn';exact hn (by simp [hx _ hn'])
        have hfull : Finset.univ ⊆ T := by
          intro a _
          fin_cases a <;> assumption
        have hh := Finset.card_le_card hfull
        simp at hh
        omega
      rw [show (14/25:ℝ)*x 0*x 1 = (14/25)*(x 0*x 1) by ring,he]
      simp
    · rw [srDelta34,if_neg hs]
      have h₁ := sq_nonneg (x 0+x 1)
      have h₂ := sq_nonneg (x 0-x 1)
      simp [srEnNorm,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
      constructor <;> nlinarith only [h₁,h₂]
  · intro y hy
    by_cases hs : s ≤ 1
    · simpa [srDelta34,hs] using hy.1
    unfold srDelta34
    rw [if_neg hs]
    have h := (hy.2 (Finset.univ : Finset (Fin 2)) (by simp;omega) (fun _ => 1)
      (by simp)).2
    rw [srQuad34] at h
    norm_num [srEnNorm,Fin.sum_univ_two] at h
    linarith

def srBareSpecialization34 : Prop :=
  ∀ (m n S : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) (d : ℕ → ℝ),
    0 < S → S ≤ m →
    (∀ k, IsLeast {δ | srEnRIP A k δ} (d k)) →
    d (3*S)+3*d (4*S) < 2 → d S ≤ 1/5 →
    let C := Real.sqrt (1-d (4*S)) - Real.sqrt ((1+d (3*S))/3)
    srRounded2 (2*(1+Real.sqrt (1/3))/C) (12.04:ℝ)

theorem srRefuteBareSpecialization34 : ¬ srBareSpecialization34 := by
  intro h
  have hh := h 2 2 1 srSmall34 srDelta34 (by decide) (by decide) srRIP34
    (by norm_num [srDelta34]) (by norm_num [srDelta34])
  change srRounded2 (srNoiseConst (7/25)) (12.04:ℝ) at hh
  have q1 : Real.sqrt (1-(7/25:ℝ)) < (85/100:ℝ) :=
    (srSqrtBand (a:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have q2 : (65/100:ℝ) ≤ Real.sqrt ((1+7/25)/3) :=
    (srSqrtBand (b:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have q3 : 0 < srNoiseDenom (7/25) := by
    unfold srNoiseDenom
    exact sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have q4 := (div_lt_iff₀ q3).mp hh.2
  unfold srNoiseDenom at q4
  obtain ⟨hl,_⟩ := srSqrtThird
  linarith

def claim_34 : Prop :=
  ∀ (m n S : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) (d : ℕ → ℝ),
    0 < S → S ≤ m →
    (∀ k, IsLeast {δ | srEnRIP A k δ} (d k)) →
    d (3*S)+3*d (4*S) < 2 → d S ≤ 1/5 → d (4*S) = 1/5 →
    let C := Real.sqrt (1-d (4*S)) - Real.sqrt ((1+d (3*S))/3)
    let noise := 2*(1+Real.sqrt (1/3))/C
    let tail := noise*Real.sqrt ((1+d (3*S))/3) + 2*Real.sqrt (1/3)
    0 < C ∧ noise ≤ srNoiseConst (1/5) ∧ tail ≤ srTailConst (1/5) ∧
      srRounded2 (srNoiseConst (1/5)) (12.04:ℝ) ∧
      srRounded2 (srTailConst (1/5)) (8.77:ℝ)

theorem prove_claim_34 : claim_34 := by
  intro m n S A d _ _ hd _ _ hd4 C noise tail
  have rip4 : srEnRIP A (4*S) (d (4*S)) := (hd _).1
  have hd3 : d (3*S) ≤ d (4*S) := (hd _).2
    ⟨rip4.1, fun T hT x hx => rip4.2 T (hT.trans (by omega)) x hx⟩
  have hs : Real.sqrt ((1+d (3*S))/3) ≤ Real.sqrt ((1+1/5)/3) :=
    Real.sqrt_le_sqrt (by linarith)
  have hC : srNoiseDenom (1/5) ≤ C := by
    dsimp [C,srNoiseDenom]
    rw [hd4]
    exact sub_le_sub_left hs _
  obtain ⟨ha,_⟩ := srSqrt20
  obtain ⟨_,hb⟩ := srOther20
  have hpos : 0 < srNoiseDenom (1/5) := by unfold srNoiseDenom; linarith
  have hn : noise ≤ srNoiseConst (1/5) := by
    dsimp [noise,srNoiseConst]
    exact div_le_div_of_nonneg_left (by positivity) hpos hC
  have ht : tail ≤ srTailConst (1/5) := by
    have hmul := mul_le_mul hn hs (Real.sqrt_nonneg _) (div_nonneg (by positivity) hpos.le)
    exact add_le_add hmul (le_refl (2*Real.sqrt (1/3:ℝ)))
  exact ⟨hpos.trans_le hC, hn, ht, srNumberReadback56⟩

end Audit.A3731
