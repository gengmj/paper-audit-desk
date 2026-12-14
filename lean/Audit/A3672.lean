import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672

open Matrix Finset
open scoped MatrixOrder

variable {m n : ℕ} {𝕜 : Type} [RCLike 𝕜]

noncomputable def ordEig {B : Matrix (Fin m) (Fin m) 𝕜} (h : B.IsHermitian)
    (i : Fin m) : ℝ :=
  h.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)

noncomputable def sv (A : Matrix (Fin m) (Fin n) 𝕜) (i : ℕ) : ℝ :=
  if h : i < m then Real.sqrt (ordEig (isHermitian_mul_conjTranspose_self A) ⟨i,h⟩)
  else 0

noncomputable def energy (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  ∑ i ∈ range m, sv A i

noncomputable def trSq (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  RCLike.re (trace (A * Aᴴ))

noncomputable def eigIndex (m : ℕ) : Fin m ≃ Fin m :=
  (finCongr (Fintype.card_fin m).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))

theorem ordEig_eq {B : Matrix (Fin m) (Fin m) 𝕜} (h : B.IsHermitian) (i : Fin m) :
    ordEig h i = h.eigenvalues (eigIndex m i) := by
  simp [IsHermitian.eigenvalues, ordEig, eigIndex]

theorem sv_nonneg (A : Matrix (Fin m) (Fin n) 𝕜) (i : ℕ) : 0 ≤ sv A i := by
  unfold sv
  split <;> positivity

theorem sv_antitone (A : Matrix (Fin m) (Fin n) 𝕜) : Antitone (sv A) := by
  intro i j h
  by_cases hj : j < m
  · simp only [sv, dite_eq_left hj, dite_eq_left (h.trans_lt hj), ordEig]
    apply Real.sqrt_le_sqrt
    apply IsHermitian.eigenvalues₀_antitone
    exact h
  · simpa only [sv, dite_eq_right hj] using sv_nonneg A i

theorem sv_fin (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) :
    sv A i = Real.sqrt ((isHermitian_mul_conjTranspose_self A).eigenvalues (eigIndex m i)) := by
  simp [sv, i.isLt, ordEig_eq]


theorem sv_sq_fin (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) :
    sv A i ^ 2 = (isHermitian_mul_conjTranspose_self A).eigenvalues (eigIndex m i) := by
  rw [sv_fin, Real.sq_sqrt (eigenvalues_self_mul_conjTranspose_nonneg A _)]

def claim_1 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℂ,
    ∑ i ∈ range m, sv A i ^ 2 = trSq A

theorem sv_sq_sum (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∑ i ∈ range m, sv A i ^ 2 = trSq A := by
  rw [← Fin.sum_univ_eq_sum_range, trSq,
    (isHermitian_mul_conjTranspose_self A).trace_eq_sum_eigenvalues, map_sum]
  simp only [sv_sq_fin, RCLike.ofReal_re]
  exact Equiv.sum_comp (eigIndex m) _

theorem prove_claim_1 : claim_1 := fun _ _ _ _ A => sv_sq_sum A

theorem trace_tail (hm : 0 < m) (A : Matrix (Fin m) (Fin n) 𝕜) :
    trSq A - sv A 0 ^ 2 = ∑ i ∈ range (m-1), sv A (i+1) ^ 2 := by
  rw [← sv_sq_sum]
  conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel hm]
  rw [sum_range_succ', add_sub_cancel_right]

theorem energy_tail (hm : 0 < m) (A : Matrix (Fin m) (Fin n) 𝕜) :
    energy A - sv A 0 = ∑ i ∈ range (m-1), sv A (i+1) := by
  unfold energy
  conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel hm]
  rw [sum_range_succ', add_sub_cancel_right]

theorem sv_vanish_width (A : Matrix (Fin m) (Fin n) 𝕜) {i : ℕ} (hi : n ≤ i) :
    sv A i = 0 := by
  by_cases h : i < m
  · by_contra hf
    have hp : 0 < sv A i := lt_of_le_of_ne (sv_nonneg A i) (Ne.symm hf)
    let H := isHermitian_mul_conjTranspose_self A
    let f : Fin (i+1) → {j // H.eigenvalues j ≠ 0} := fun k =>
      ⟨eigIndex m ⟨k.val,by omega⟩,by
        have hh := hp.trans_le (sv_antitone A (show k.val ≤ i by omega))
        have ht := sv_fin A (⟨k.val,by omega⟩ : Fin m)
        change sv A k.val = _ at ht
        rw [ht] at hh
        exact (Real.sqrt_pos.mp hh).ne'⟩
    have hinj : Function.Injective f := by
      intro x y hxy
      have hu := (eigIndex m).injective (congrArg Subtype.val hxy)
      exact Fin.ext (congrArg (Fin.val (n := m)) hu)
    have hk := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin,← H.rank_eq_card_non_zero_eigs] at hk
    exact Nat.not_succ_le_self i (hk.trans ((rank_mul_le_left A Aᴴ).trans (A.rank_le_width.trans hi)))
  simp [sv,h]

noncomputable def printedEnergy (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  ∑ i ∈ range n, sv A i

theorem energy_printed (A : Matrix (Fin m) (Fin n) 𝕜) : printedEnergy A = energy A := by
  rcases le_total n m with h|h
  · exact sum_subset (range_mono h) fun i _ hi =>
      sv_vanish_width A (Nat.le_of_not_lt (mt mem_range.mpr hi))
  exact (sum_subset (f := sv A) (range_mono h) fun i _ hi =>
    by simp [sv,mt mem_range.mpr hi]).symm

def claim_2 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℂ,
    Antitone (sv A) ∧
    trSq A - sv A 0 ^ 2 = ∑ i ∈ range (m-1), sv A (i+1) ^ 2 ∧
    trSq A - sv A 0 ^ 2 ≤ sv A 1 * (printedEnergy A - sv A 0)

theorem tail_le (hm : 0 < m) (A : Matrix (Fin m) (Fin n) 𝕜) :
    trSq A - sv A 0 ^ 2 ≤ sv A 1 * (energy A - sv A 0) := by
  rw [trace_tail hm, energy_tail hm, Finset.mul_sum]
  exact sum_le_sum fun i _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (sv_antitone A (Nat.le_add_left _ _)) (sv_nonneg _ _)

theorem prove_claim_2 : claim_2 := by
  intro m n hm _ A
  rw [energy_printed]
  exact ⟨sv_antitone A,trace_tail (by omega) A, tail_le (by omega) A⟩

def NotConstant (A : Matrix (Fin m) (Fin n) 𝕜) : Prop :=
  ∃ i j k l, A i j ≠ A k l

def lowerExtended : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℂ,
    NotConstant A →
      sv A 0 + (trSq A - sv A 0 ^ 2) / sv A 1 ≤ energy A

theorem sv_prod_det (A : Matrix (Fin m) (Fin n) ℂ) :
    (A * Aᴴ).det = ∏ i : Fin m, ((sv A i ^ 2 : ℝ) : ℂ) := by
  rw [(isHermitian_mul_conjTranspose_self A).det_eq_prod_eigenvalues]
  simp only [sv_sq_fin]
  exact (Equiv.prod_comp (eigIndex m)
    (fun i => ((isHermitian_mul_conjTranspose_self A).eigenvalues i : ℂ))).symm

theorem rank_one_domain :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, NotConstant A ∧ sv A 1 = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  have nc : NotConstant A := by
    refine ⟨0, 0, 1, 1, ?_⟩
    simp [A]
  have hd : (A * Aᴴ).det = 0 := by
    simp only [det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    norm_num [A]
  rw [sv_prod_det, Fin.prod_univ_two] at hd
  refine ⟨A,nc,?_⟩
  by_contra h1
  have h0 : 0 < sv A 0 :=
    (lt_of_le_of_ne (sv_nonneg A 1) (Ne.symm h1)).trans_le
      (sv_antitone A (by decide : 0 ≤ (1 : ℕ)))
  simp [h1, h0.ne'] at hd

theorem lower_bound (hm : 0 < m) (A : Matrix (Fin m) (Fin n) 𝕜) (h : sv A 1 ≠ 0) :
    sv A 0 + (trSq A - sv A 0 ^ 2) / sv A 1 ≤ energy A := by
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (lt_of_le_of_ne (sv_nonneg _ _) h.symm), mul_comm]
  exact tail_le hm A

theorem singular_tail_zero (hm : 0 < m) (A : Matrix (Fin m) (Fin n) 𝕜) (hz : sv A 1 = 0) :
    trSq A = sv A 0 ^ 2 ∧ energy A = sv A 0 := by
  have tail (i : ℕ) : sv A (i+1) = 0 :=
    le_antisymm ((sv_antitone A (by omega : 1 ≤ i+1)).trans_eq hz) (sv_nonneg _ _)
  constructor
  · apply sub_eq_zero.mp
    simp [trace_tail hm,tail]
  · apply sub_eq_zero.mp
    simp [energy_tail hm,tail]

theorem tail_ratio_bounds (hm : 0 < m) (A : Matrix (Fin m) (Fin n) 𝕜) :
    0 ≤ (trSq A - sv A 0 ^ 2) / sv A 1 ∧
    (trSq A - sv A 0 ^ 2) / sv A 1 ≤ ((m-1:ℕ) : ℝ) * sv A 1 := by
  constructor
  · rw [trace_tail hm]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sv_nonneg _ _)
  by_cases h : sv A 1 = 0
  · simp [h]
  apply le_trans (le_sub_iff_add_le'.mpr (lower_bound hm A h))
  rw [energy_tail hm]
  simpa using (sum_le_card_nsmul (range (m-1)) (fun j => sv A (j+1)) (sv A 1)
    (fun i _ => sv_antitone A (Nat.le_add_left _ _)))

theorem tail_ratio_limit (hm : 0 < m) (A : ℕ → Matrix (Fin m) (Fin n) 𝕜)
    (ha : Filter.Tendsto (fun j => sv (A j) 1) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j => (trSq (A j) - sv (A j) 0 ^ 2) / sv (A j) 1)
      Filter.atTop (nhds 0) := by
  have hu := ha.const_mul ((m-1:ℕ) : ℝ)
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun j => (tail_ratio_bounds hm (A j)).1) (fun j => (tail_ratio_bounds hm (A j)).2)

theorem lowerExtended_holds : lowerExtended := by
  intro m n hm _ A _
  by_cases h : sv A 1 = 0
  · obtain ⟨ht,he⟩ := singular_tail_zero (by omega) A h
    rw [ht,he,sub_self,zero_div,add_zero]
  exact lower_bound (by omega) A h

open Polynomial

theorem hChar {A : Matrix (Fin n) (Fin n) 𝕜} (h : A.IsHermitian) :
    (A * Aᴴ).charpoly = ∏ i, (X - C ((h.eigenvalues i : 𝕜) ^ 2)) := by
  conv_lhs => rw [h.eq, h.spectral_theorem, ← map_mul, diagonal_mul_diagonal,
    Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self,
    one_mul, charpoly_diagonal]
  simp [sq]

theorem sv_char (A : Matrix (Fin m) (Fin n) 𝕜) :
    (A * Aᴴ).charpoly.roots =
      univ.val.map (fun i : Fin m => ((sv A i ^ 2 : ℝ) : 𝕜)) := by
  rw [(isHermitian_mul_conjTranspose_self A).roots_charpoly_eq_eigenvalues]
  simp only [sv_sq_fin]
  change _ = univ.val.map
    ((RCLike.ofReal ∘ (isHermitian_mul_conjTranspose_self A).eigenvalues) ∘ eigIndex m)
  conv_rhs => rw [← Multiset.map_map]
  have he : univ.val.map (eigIndex m) = univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv (eigIndex m))
  rw [he]

theorem herm_sv {A : Matrix (Fin n) (Fin n) 𝕜} (h : A.IsHermitian) :
    univ.val.map (fun i : Fin n => sv A i) =
      univ.val.map (fun i : Fin n => |h.eigenvalues i|) := by
  have e := sv_char A
  rw [hChar h, Polynomial.roots_prod] at e
  · simp only [roots_X_sub_C, Multiset.bind_singleton] at e
    have r := congrArg (Multiset.map fun x : 𝕜 => Real.sqrt (RCLike.re x)) e.symm
    simp only [Multiset.map_map, Function.comp_def, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (sv_nonneg A _)] at r
    exact r
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

def claim_4 : Prop :=
  ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℂ, ∀ h : A.IsHermitian,
    Antitone (sv A) ∧ univ.val.map (fun i : Fin n => sv A i) =
      univ.val.map (fun i : Fin n => |h.eigenvalues i|)

theorem prove_claim_4 : claim_4 :=
  fun _ A h => ⟨sv_antitone A, herm_sv h⟩

theorem eig_le_max (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) :
    (isHermitian_mul_conjTranspose_self A).eigenvalues i ≤ sv A 0 ^ 2 := by
  obtain ⟨j, rfl⟩ := (eigIndex m).surjective i
  rw [← sv_sq_fin]
  exact pow_le_pow_left₀ (sv_nonneg A _) (sv_antitone A (Nat.zero_le _)) _

theorem top_psd (A : Matrix (Fin m) (Fin n) ℝ) :
    ((sv A 0 ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) - A * Aᴴ).PosSemidef := by
  let h := isHermitian_mul_conjTranspose_self A
  let U := h.eigenvectorUnitary
  let v : Fin m → ℝ := fun _ => sv A 0 ^ 2
  have d : (diagonal v - diagonal (RCLike.ofReal ∘ h.eigenvalues)).PosSemidef := by
    rw [diagonal_sub, posSemidef_diagonal_iff]
    exact fun i => sub_nonneg.mpr (eig_le_max A i)
  have pos := d.mul_mul_conjTranspose_same (U : Matrix (Fin m) (Fin m) ℝ)
  have dv : diagonal v = (sv A 0 ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [← diagonal_one, ← diagonal_smul]
    congr 1
    ext
    simp [v]
  rw [Matrix.mul_sub, Matrix.sub_mul, dv, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    ← star_eq_conjTranspose, U.property.2] at pos
  conv => arg 1; rhs; rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact pos

theorem rayleigh (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) :
    x ⬝ᵥ ((A * Aᴴ) *ᵥ x) ≤ sv A 0 ^ 2 * (x ⬝ᵥ x) := by
  have h := (top_psd A).dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h
  exact sub_nonneg.mp h

noncomputable def mass (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ j, ∑ i, |A i j|

def NonnegMat (A : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ i j, 0 ≤ A i j

def TopEntry (A : Matrix (Fin m) (Fin n) ℝ) (a : ℝ) : Prop :=
  (∀ i j, A i j ≤ a) ∧ ∃ i j, A i j = a

theorem nonneg_mass (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ mass A := by
  unfold mass
  positivity

theorem mass_eq_sum {A : Matrix (Fin m) (Fin n) ℝ} (h : NonnegMat A) :
    mass A = ∑ j, ∑ i, A i j := by
  simp [mass, abs_of_nonneg (h _ _)]

theorem col_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    ∑ j, (∑ i, A i j) ^ 2 ≤ sv A 0 ^ 2 * (m : ℝ) := by
  have h := rayleigh A (fun _ => 1)
  rw [← mulVec_mulVec, dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial, mulVec_transpose] at h
  simpa [dotProduct, vecMul, sq] using h

theorem top_lb {A : Matrix (Fin m) (Fin n) ℝ} (h : NonnegMat A)
    (hm : 0 < m) (hn : 0 < n) :
    mass A / Real.sqrt ((m : ℝ) * n) ≤ sv A 0 := by
  have hp : 0 < Real.sqrt ((m : ℝ) * n) := by positivity
  rw [div_le_iff₀ hp]
  apply le_of_sq_le_sq _ (mul_nonneg (sv_nonneg _ _) hp.le)
  rw [mul_pow, Real.sq_sqrt (by positivity), mass_eq_sum h]
  have hs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => ∑ i, A i j)
  rw [card_univ, Fintype.card_fin] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left (col_sq A) (Nat.cast_nonneg n)).trans_eq
    (by ring))

def claim_5 : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℝ, NonnegMat A →
    let x : Fin m → ℝ := fun _ => 1
    x ⬝ᵥ ((A * Aᴴ) *ᵥ x) ≤ sv A 0 ^ 2 * (m : ℝ) ∧
      mass A / Real.sqrt ((m : ℝ) * n) ≤ sv A 0

theorem prove_claim_5 : claim_5 := by
  intro m n hm hmn A h
  refine ⟨?_, top_lb h hm (hm.trans_le hmn)⟩
  simpa [dotProduct] using rayleigh A (fun _ => 1)

theorem trace_real (A : Matrix (Fin m) (Fin n) ℝ) :
    trSq A = ∑ j, ∑ i, A i j ^ 2 := by
  rw [trSq, trace_mul_comm]
  simp [Matrix.trace, Matrix.mul_apply, sq]

theorem trace_pos (A : Matrix (Fin m) (Fin n) 𝕜) : 0 ≤ trSq A := by
  rw [← sv_sq_sum]
  positivity

theorem trace_max {A : Matrix (Fin m) (Fin n) ℝ} {a : ℝ}
    (h : NonnegMat A) (ha : ∀ i j, A i j ≤ a) :
    trSq A ≤ a * mass A := by
  rw [trace_real, mass_eq_sum h, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (ha i j) (h i j)

def claim_6 : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℝ, ∀ a : ℝ,
    NonnegMat A → TopEntry A a →
    trSq A = ∑ j, ∑ i, |A i j| ^ 2 ∧ (∑ j, ∑ i, |A i j| ^ 2) = ∑ j, ∑ i, A i j ^ 2 ∧
    (∑ j, ∑ i, A i j ^ 2) ≤ a * ∑ j, ∑ i, A i j ∧ a * ∑ j, ∑ i, A i j = a * mass A

theorem prove_claim_6 : claim_6 := by
  intro m n _ _ A a h ha
  simpa only [sq_abs, ← trace_real, ← mass_eq_sum h, true_and, and_true] using trace_max h ha.1

theorem top_le_trace (hm : 0 < m) (A : Matrix (Fin m) (Fin n) 𝕜) :
    sv A 0 ^ 2 ≤ trSq A := by
  apply sub_nonneg.mp
  rw [trace_tail hm]
  positivity

theorem qm (hm : 0 < m) (A : Matrix (Fin m) (Fin n) 𝕜) :
    energy A - sv A 0 ≤ Real.sqrt (((m : ℝ) - 1) * (trSq A - sv A 0 ^ 2)) := by
  rw [trace_tail hm, energy_tail hm]
  apply Real.le_sqrt_of_sq_le
  have h := sq_sum_le_card_mul_sum_sq (s := range (m-1)) (f := fun i => sv A (i+1))
  rwa [card_range, Nat.cast_sub hm, Nat.cast_one] at h

def claim_7 : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℝ, NonnegMat A →
    energy A - sv A 0 ≤ Real.sqrt (((m : ℝ) - 1) * ∑ i ∈ range (n-1), sv A (i+1) ^ 2) ∧
    Real.sqrt (((m : ℝ) - 1) * ∑ i ∈ range (n-1), sv A (i+1) ^ 2) =
      Real.sqrt (((m : ℝ) - 1) * (trSq A - sv A 0 ^ 2))

theorem prove_claim_7 : claim_7 := by
  intro m n hm hmn A _
  have z : trSq A - sv A 0 ^ 2 = ∑ i ∈ range (n-1), sv A (i+1) ^ 2 := by
    rw [trace_tail hm]
    apply sum_subset (range_mono (by omega : m - 1 ≤ n - 1))
    intro i _ hi
    rw [mem_range] at hi
    simp [sv, show ¬i + 1 < m by omega]
  rw [← z]
  exact ⟨qm hm A, rfl⟩

noncomputable def envelope (m : ℕ) (T x : ℝ) : ℝ :=
  x + Real.sqrt (((m : ℝ) - 1) * (T - x ^ 2))

theorem env_decreases (hm : 0 < m) {T : ℝ} (hT : 0 ≤ T) :
    StrictAntiOn (envelope m T) (Set.Icc (Real.sqrt (T / m)) (Real.sqrt T)) := by
  intro x hx y hy hxy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx0 := (Real.sqrt_nonneg _).trans hx.1
  have hy0 := hx0.trans hxy.le
  have hs : T ≤ (m : ℝ) * x ^ 2 := by
    rw [mul_comm, ← div_le_iff₀ hm0]
    exact (Real.sqrt_le_iff.mp hx.1).2
  have ht := (Real.le_sqrt hy0 hT).mp hy.2
  have hsq : x ^ 2 < y ^ 2 := by nlinarith
  have hm2 : (2 : ℝ) ≤ m := by
    by_cases h : m = 1
    · rw [h, Nat.cast_one, one_mul] at hs
      exact False.elim (hsq.not_ge (ht.trans hs))
    exact_mod_cast (show 2 ≤ m by omega)
  let d := (m : ℝ) - 1
  have hd : 1 ≤ d := by unfold d; linarith
  have hd0 : 0 < d := by linarith
  let b := Real.sqrt (d * (T - y ^ 2))
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = d * (T - y ^ 2) :=
    Real.sq_sqrt (mul_nonneg hd0.le (sub_nonneg.mpr ht))
  have hb_lt : b < d * x := by
    apply lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hd0.le hx0)
    rw [hb2, mul_pow, sq d, mul_assoc]
    apply mul_lt_mul_of_pos_left _ hd0
    unfold d
    linarith
  change y + b < x + Real.sqrt (d * (T - x ^ 2))
  rw [← sub_lt_iff_lt_add']
  apply Real.lt_sqrt_of_sq_lt
  have key : y - x + 2 * b < d * (y + x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hxy.le)]
  nlinarith [mul_lt_mul_of_pos_left key (sub_pos.mpr hxy)]

def claim_8 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ T : ℝ, 0 ≤ T →
    StrictAntiOn (envelope m T) (Set.Icc (Real.sqrt (T / m)) (Real.sqrt T))

theorem prove_claim_8 : claim_8 := fun _ hm _ hT => env_decreases hm hT

theorem refined_upper (A : Matrix (Fin m) (Fin n) 𝕜) (hm : 0 < m)
    {x : ℝ} (hx : Real.sqrt (trSq A / m) ≤ x) (ht : x ≤ sv A 0) :
    energy A ≤ envelope m (trSq A) x := by
  have hu : sv A 0 ≤ Real.sqrt (trSq A) := Real.le_sqrt_of_sq_le (top_le_trace hm A)
  have q : energy A ≤ envelope m (trSq A) (sv A 0) := by
    unfold envelope
    rw [add_comm, ← sub_le_iff_le_add]
    exact qm hm A
  exact q.trans ((env_decreases hm (trace_pos A)).antitoneOn
    ⟨hx, ht.trans hu⟩ ⟨hx.trans ht, hu⟩ ht)

theorem density_threshold {A : Matrix (Fin m) (Fin n) ℝ} {a : ℝ}
    (hm : 0 < m) (hn : 0 < n) (h : NonnegMat A) (ha : ∀ i j, A i j ≤ a)
    (hd : (n : ℝ) * a ≤ mass A) :
    Real.sqrt (trSq A / m) ≤ mass A / Real.sqrt ((m : ℝ) * n) := by
  have hM := nonneg_mass A
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := trace_max h ha
  calc
    _ ≤ a * mass A * ((m : ℝ) * n) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = (n * a) * mass A * m := by ring
    _ ≤ mass A * mass A * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hM) (by positivity)
    _ = _ := by ring

def claim_9 : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℝ, ∀ a : ℝ,
    NonnegMat A → TopEntry A a → (n : ℝ) * a ≤ mass A →
    Real.sqrt (trSq A / m) ≤ mass A / Real.sqrt ((m : ℝ) * n)

theorem prove_claim_9 : claim_9 := by
  intro m n hm hmn A a h ha hd
  exact density_threshold hm (hm.trans_le hmn) h ha.1 hd

theorem dense_upper {A : Matrix (Fin m) (Fin n) ℝ} {a : ℝ}
    (hm : 0 < m) (hn : 0 < n) (h : NonnegMat A) (ha : ∀ i j, A i j ≤ a)
    (hd : (n : ℝ) * a ≤ mass A) :
    energy A ≤ mass A / Real.sqrt ((m : ℝ) * n) +
      Real.sqrt (((m : ℝ) - 1) * (trSq A - mass A ^ 2 / ((m : ℝ) * n))) := by
  have r := refined_upper A hm (density_threshold hm hn h ha hd) (top_lb h hm hn)
  rwa [envelope, div_pow, Real.sq_sqrt (by positivity)] at r

def claim_10 : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℝ, ∀ a : ℝ,
    NonnegMat A → TopEntry A a → (n : ℝ) * a ≤ mass A →
    energy A ≤ mass A / Real.sqrt ((m : ℝ) * n) +
      Real.sqrt (((m : ℝ) - 1) * (trSq A - mass A ^ 2 / ((m : ℝ) * n)))

theorem prove_claim_10 : claim_10 := by
  intro m n hm hmn A a h ha hd
  exact dense_upper hm (hm.trans_le hmn) h ha.1 hd

def refinedEstimate : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℝ, ∀ a x : ℝ,
    NonnegMat A → TopEntry A a → (n : ℝ) * a ≤ mass A →
    mass A / Real.sqrt ((m : ℝ) * n) ≤ x → x ≤ sv A 0 →
    energy A ≤ envelope m (trSq A) x ∧
    envelope m (trSq A) x ≤ envelope m (trSq A) (mass A / Real.sqrt ((m : ℝ) * n))

theorem refinedEstimate_holds : refinedEstimate := by
  intro m n hm hmn A a x h ha hd hx ht
  have hl := density_threshold hm (hm.trans_le hmn) h ha.1 hd
  have hu := ht.trans (Real.le_sqrt_of_sq_le (top_le_trace hm A))
  exact ⟨refined_upper A hm (hl.trans hx) ht, (env_decreases hm (trace_pos A)).antitoneOn
    ⟨hl, hx.trans hu⟩ ⟨hl.trans hx, hu⟩ hx⟩

noncomputable def linBound (m n : ℕ) (a s : ℝ) : ℝ :=
  s / Real.sqrt ((m : ℝ) * n) +
    Real.sqrt (((m : ℝ) - 1) * (a * s - s ^ 2 / ((m : ℝ) * n)))

noncomputable def absBound (m n : ℕ) (a : ℝ) : ℝ :=
  a * (((m : ℝ) + Real.sqrt m) * Real.sqrt n) / 2

noncomputable def optimum (m n : ℕ) (a : ℝ) : ℝ :=
  ((m : ℝ) + Real.sqrt m) * a * n / 2

theorem dense_chain {A : Matrix (Fin m) (Fin n) ℝ} {a : ℝ}
    (hm : 0 < m) (h : NonnegMat A) (ha : ∀ i j, A i j ≤ a) :
    mass A / Real.sqrt ((m : ℝ) * n) +
      Real.sqrt (((m : ℝ) - 1) * (trSq A - mass A ^ 2 / ((m : ℝ) * n))) ≤
        linBound m n a (mass A) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (sub_le_sub (trace_max h ha) le_rfl) (sub_nonneg.mpr hm1)))

def claim_12 : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℝ, ∀ a : ℝ,
    NonnegMat A → TopEntry A a → (n : ℝ) * a ≤ mass A → energy A ≤ linBound m n a (mass A)

theorem prove_claim_12 : claim_12 := by
  intro m n hm hmn A a h ha hd
  exact (dense_upper hm (hm.trans_le hmn) h ha.1 hd).trans (dense_chain hm h ha.1)

theorem mass_cap {A : Matrix (Fin m) (Fin n) ℝ} {a : ℝ}
    (h : NonnegMat A) (ha : ∀ i j, A i j ≤ a) : mass A ≤ a * (m * (n : ℝ)) := by
  rw [mass_eq_sum h]
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin m, a :=
      sum_le_sum fun j _ => sum_le_sum fun i _ => ha i j
    _ = _ := by simp; ring

theorem sqrt_size (hm : 0 < m) : 1 ≤ Real.sqrt m := by
  apply Real.le_sqrt_of_sq_le
  rw [one_pow]
  exact_mod_cast hm

theorem cap_eq (m n : ℕ) (a : ℝ) :
    absBound m n a = (1 + Real.sqrt m) * (a * Real.sqrt ((m : ℝ) * n)) / 2 := by
  rw [absBound, Real.sqrt_mul (by positivity)]
  have hm := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  linear_combination -a * Real.sqrt n / 2 * hm

theorem box_bound {r c x : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c) (hx : x ≤ c) :
    x + Real.sqrt ((r ^ 2 - 1) * (c * x - x ^ 2)) ≤ (1 + r) * c / 2 := by
  rw [← le_sub_iff_add_le', Real.sqrt_le_iff]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hr hc]
  · nlinarith [sq_nonneg (r * x - (1 + r) * c / 2)]

theorem box_eq {r c x : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c)
    (he : r * x = (1 + r) * c / 2) :
    x + Real.sqrt ((r ^ 2 - 1) * (c * x - x ^ 2)) = (1 + r) * c / 2 := by
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right (he.symm ▸ by positivity : 0 ≤ r*x)
    (by linarith : 0 < r)
  have hpos : 0 ≤ (1+r)*c/2 - x := by nlinarith
  have heq : (r ^ 2 - 1) * (c * x - x ^ 2) = ((1+r)*c/2 - x) ^ 2 := by
    have hsq : (r * x - (1 + r) * c / 2) ^ 2 = 0 := by rw [he, sub_self]; norm_num
    nlinarith
  rw [heq, Real.sqrt_sq hpos]
  ring

theorem lin_rewrite (hm : 0 < m) (hn : 0 < n) (a s : ℝ) :
    linBound m n a s =
      let r := Real.sqrt m
      let c := a * Real.sqrt ((m : ℝ) * n)
      let x := s / Real.sqrt ((m : ℝ) * n)
      x + Real.sqrt ((r ^ 2 - 1) * (c * x - x ^ 2)) := by
  have hp : Real.sqrt ((m : ℝ) * n) ≠ 0 := by positivity
  dsimp only [linBound]
  rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity),
    mul_assoc a, mul_div_cancel₀ _ hp]

theorem lin_upper (hm : 0 < m) (hn : 0 < n) {a s : ℝ}
    (ha : 0 ≤ a) (hs : s ≤ a * (m * (n : ℝ))) :
    linBound m n a s ≤ absBound m n a := by
  rw [cap_eq, lin_rewrite hm hn]
  apply box_bound (sqrt_size hm) (by positivity)
  rw [div_le_iff₀ (by positivity), mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
  exact hs

theorem lin_attained (hm : 0 < m) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) :
    linBound m n a (optimum m n a) = absBound m n a := by
  rw [cap_eq, lin_rewrite hm hn]
  apply box_eq (sqrt_size hm) (by positivity)
  rw [← mul_div_assoc, div_eq_iff (by positivity), optimum]
  have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ m * (n : ℝ) by positivity)
  linear_combination a*n/2 * h1 - (1 + Real.sqrt m)*a/2 * h2

def claim_13 : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n → ∀ a : ℝ, 0 ≤ a →
    optimum m n a ∈ Set.Icc (n * a) (a * (m * (n : ℝ))) ∧
    linBound m n a (optimum m n a) = absBound m n a ∧
    ∀ s ∈ Set.Icc (n * a) (a * (m * (n : ℝ))),
      linBound m n a s ≤ linBound m n a (optimum m n a)

theorem prove_claim_13 : claim_13 := by
  intro m n hm hmn a ha
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 := sqrt_size hm
  have h3 : Real.sqrt m ≤ m := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hn := hm.trans_le hmn
  refine ⟨⟨?_, ?_⟩, lin_attained hm hn ha, fun s hs => ?_⟩
  · unfold optimum
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) + Real.sqrt m - 2 by linarith)
      (show 0 ≤ a * n by positivity)]
  · unfold optimum
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ a * n by positivity)]
  · rw [lin_attained hm hn ha]
    exact lin_upper hm hn ha hs.2

theorem max_nonneg {A : Matrix (Fin m) (Fin n) ℝ} {a : ℝ}
    (h : NonnegMat A) (ha : TopEntry A a) : 0 ≤ a := by
  obtain ⟨i, j, rfl⟩ := ha.2
  exact h i j

def claim_14 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → m ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℝ, ∀ a : ℝ,
    NonnegMat A → TopEntry A a → (n : ℝ) * a ≤ mass A →
    let B := mass A / Real.sqrt ((m : ℝ) * n) +
      Real.sqrt (((m : ℝ) - 1) * (trSq A - mass A ^ 2 / ((m : ℝ) * n)))
    energy A ≤ B ∧ B ≤ absBound m n a

theorem prove_claim_14 : claim_14 := by
  intro m n hm hmn A a h ha hd
  have hm0 : 0 < m := by omega
  have hn := hm0.trans_le hmn
  exact ⟨dense_upper hm0 hn h ha.1 hd, (dense_chain hm0 h ha.1).trans
    (lin_upper hm0 hn (max_nonneg h ha) (mass_cap h ha.1))⟩

theorem general_qm (A : Matrix (Fin m) (Fin n) 𝕜) :
    energy A ≤ Real.sqrt (m * trSq A) := by
  rw [energy, ← sv_sq_sum]
  apply Real.le_sqrt_of_sq_le
  simpa only [card_range] using
    (sq_sum_le_card_mul_sum_sq (s := range m) (f := sv A))

theorem sparse_chain {A : Matrix (Fin m) (Fin n) ℝ} {a : ℝ}
    (hm : 0 < m) (h : NonnegMat A) (ha : ∀ i j, A i j ≤ a) (ha0 : 0 ≤ a)
    (hd : mass A < (n : ℝ) * a) :
    energy A ≤ Real.sqrt (m * trSq A) ∧
    Real.sqrt (m * trSq A) ≤ Real.sqrt (m * a * mass A) ∧
    Real.sqrt (m * a * mass A) ≤ Real.sqrt ((m : ℝ) * n) * a ∧
    Real.sqrt ((m : ℝ) * n) * a ≤ absBound m n a := by
  refine ⟨general_qm A, ?_, ?_, ?_⟩
  · rw [mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (trace_max h ha) (by positivity))
  · rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    refine ⟨by positivity, ?_⟩
    exact (mul_le_mul_of_nonneg_left hd.le (by positivity : (0 : ℝ) ≤ m * a)).trans_eq (by ring)
  · rw [cap_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr (sqrt_size hm))
      (show 0 ≤ a * Real.sqrt ((m : ℝ) * n) by positivity)]

def claim_15 : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℝ, ∀ a : ℝ,
    NonnegMat A → TopEntry A a → mass A < (n : ℝ) * a →
    energy A ≤ Real.sqrt (m * trSq A) ∧
    Real.sqrt (m * trSq A) ≤ Real.sqrt (m * a * mass A) ∧
    Real.sqrt (m * a * mass A) ≤ Real.sqrt ((m : ℝ) * n) * a ∧
    Real.sqrt ((m : ℝ) * n) * a ≤ absBound m n a

theorem prove_claim_15 : claim_15 :=
  fun _ _ hm _ _ _ h ha hd => sparse_chain hm h ha.1 (max_nonneg h ha) hd

theorem absolute_upper {A : Matrix (Fin m) (Fin n) ℝ} {a : ℝ}
    (hm : 0 < m) (hn : 0 < n) (h : NonnegMat A) (ha : ∀ i j, A i j ≤ a)
    (ha0 : 0 ≤ a) : energy A ≤ absBound m n a := by
  rcases le_or_gt (n * a) (mass A) with hd|hd
  · exact (dense_upper hm hn h ha hd).trans ((dense_chain hm h ha).trans
      (lin_upper hm hn ha0 (mass_cap h ha)))
  · obtain ⟨h1,h2,h3,h4⟩ := sparse_chain hm h ha ha0 hd
    exact h1.trans (h2.trans (h3.trans h4))

def claim_16 : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n → ∀ A : Matrix (Fin m) (Fin n) ℝ, ∀ a : ℝ,
    NonnegMat A → TopEntry A a →
    energy A ≤ a * (((m : ℝ) + Real.sqrt m) * Real.sqrt n) / 2

theorem prove_claim_16 : claim_16 :=
  fun _ _ hm hmn _ _ h ha => absolute_upper hm (hm.trans_le hmn) h ha.1 (max_nonneg h ha)

open scoped Classical

noncomputable def adjacency (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ

noncomputable def edgeCount (G : SimpleGraph (Fin n)) : ℕ := G.edgeFinset.card

theorem adj_entry (G : SimpleGraph (Fin n)) (i j : Fin n) :
    adjacency G i j = if G.Adj i j then 1 else 0 := G.adjMatrix_apply i j

theorem adj_mem (G : SimpleGraph (Fin n)) (i j : Fin n) :
    adjacency G i j = 0 ∨ adjacency G i j = 1 := by
  rw [adj_entry]
  split <;> simp

theorem adj_nonneg (G : SimpleGraph (Fin n)) : NonnegMat (adjacency G) := by
  intro i j
  rcases adj_mem G i j with h|h <;> simp [h]

theorem adj_le_one (G : SimpleGraph (Fin n)) : ∀ i j, adjacency G i j ≤ 1 := by
  intro i j
  rcases adj_mem G i j with h|h <;> simp [h]

theorem adj_mass (G : SimpleGraph (Fin n)) :
    mass (adjacency G) = 2 * (edgeCount G : ℝ) := by
  have hs (i : Fin n) : ∑ j, adjacency G i j = (G.degree i : ℝ) := by
    simpa [adjacency, Matrix.mulVec, dotProduct] using
      (SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (a := (1 : ℝ)) (v := i))
  rw [mass_eq_sum (adj_nonneg G), Finset.sum_comm]
  simp_rw [hs]
  unfold edgeCount
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem adj_trace (G : SimpleGraph (Fin n)) :
    trSq (adjacency G) = mass (adjacency G) := by
  rw [trace_real, mass_eq_sum (adj_nonneg G)]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rcases adj_mem G i j with h|h <;> simp [h]

theorem abs_graph (n : ℕ) : absBound n n 1 = (n : ℝ) / 2 * (1 + Real.sqrt n) := by
  rw [absBound]
  linear_combination Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n) / 2

def claim_17 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n), ∀ m : ℕ, edgeCount G = m →
    (n : ℝ) / 2 ≤ m →
    let B := 2 * (m : ℝ) / n +
      Real.sqrt (((n : ℝ) - 1) * (2 * (m : ℝ) - (2 * (m : ℝ) / n) ^ 2))
    energy (adjacency G) ≤ B ∧ B ≤ (n : ℝ) / 2 * (1 + Real.sqrt n)

theorem prove_claim_17 : claim_17 := by
  intro n hn G m he hm
  have es : mass (adjacency G) = 2 * (m : ℝ) := by rw [adj_mass, he]
  have hd : n * (1 : ℝ) ≤ mass (adjacency G) := by rw [es]; linarith
  have hu := dense_upper hn hn (adj_nonneg G) (adj_le_one G) hd
  have hv := (dense_chain hn (adj_nonneg G) (adj_le_one G)).trans
    (lin_upper hn hn (zero_le_one) (mass_cap (adj_nonneg G) (adj_le_one G)))
  rw [abs_graph] at hv
  have sqn : Real.sqrt ((n : ℝ) * n) = n := by rw [← sq, Real.sqrt_sq (by positivity)]
  rw [adj_trace, es, sqn] at hu hv
  dsimp only
  rw [div_pow, sq (n : ℝ)]
  exact ⟨hu, hv⟩

abbrev Up (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
abbrev Toss (n : ℕ) := Up n → Bool

def linked (w : Toss n) (i j : Fin n) : Prop :=
  if h : i < j then w ⟨(i,j),h⟩ = true else
  if h : j < i then w ⟨(j,i),h⟩ = true else False

def graphOf (w : Toss n) : SimpleGraph (Fin n) where
  Adj := linked w
  symm := ⟨by
    intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · simp [linked, h, not_lt.mpr h.le]
    · exact id
    · simp [linked, h, not_lt.mpr h.le]⟩
  loopless := ⟨by intro i; simp [linked]⟩

noncomputable def graphEquiv (n : ℕ) : Toss n ≃ SimpleGraph (Fin n) where
  toFun := graphOf
  invFun G e := decide (G.Adj e.val.1 e.val.2)
  left_inv w := by
    funext e
    rcases e with ⟨⟨i,j⟩,h⟩
    change i < j at h
    simp [graphOf, linked, h]
  right_inv G := by
    ext i j
    rcases lt_trichotomy i j with h|rfl|h
    · simp [graphOf, linked, h]
    · simp [graphOf]
    · simp [graphOf, linked, h, not_lt.mpr h.le, G.adj_comm (v := j)]

noncomputable def adjT (w : Toss n) := adjacency (graphOf w)

theorem adjT_entry (w : Toss n) (e : Up n) :
    adjT w e.val.1 e.val.2 = if w e then 1 else 0 := by
  rcases e with ⟨⟨i,j⟩,h⟩
  change i < j at h
  simp [adjT, adj_entry, graphOf, linked, h]

def turn (e : Up n) (w : Toss n) : Toss n := fun r => if r = e then !(w r) else w r

def turnEquiv (e : Up n) : Toss n ≃ Toss n :=
  Function.Involutive.toPerm (turn e) (by
    intro w
    funext r
    by_cases h : r = e <;> simp [turn, h])

open scoped BigOperators

theorem avg_reindex {α β : Type} [Fintype α] [Fintype β] (u : α ≃ β) (f : β → ℝ) :
    (𝔼 a, f (u a)) = 𝔼 b, f b := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, u.sum_comp, card_univ,
    Fintype.card_congr u, card_univ]

theorem turn_avg (e : Up n) (f : Toss n → ℝ) :
    (𝔼 w, f (turn e w)) = 𝔼 w, f w := avg_reindex (turnEquiv e) f

theorem mean_entry (e : Up n) : (𝔼 w : Toss n, adjT w e.val.1 e.val.2) = 1/2 := by
  have t := turn_avg e (fun w => adjT w e.val.1 e.val.2)
  have hadd : (𝔼 w, (adjT w e.val.1 e.val.2 + adjT (turn e w) e.val.1 e.val.2)) = (1 : ℝ) := by
    have eq (w : Toss n) : adjT w e.val.1 e.val.2 + adjT (turn e w) e.val.1 e.val.2 = 1 := by
      rw [adjT_entry, adjT_entry]
      cases h : w e <;> simp [turn, h]
    simp_rw [eq]
    exact expect_const univ_nonempty _
  rw [expect_add_distrib, t] at hadd
  linarith

noncomputable def tossMean (f : Toss n → ℝ) : ℝ :=
  (∑ w : Toss n, f w) / (Fintype.card (Toss n) : ℝ)

theorem tossMean_eq (f : Toss n → ℝ) : tossMean f = 𝔼 w, f w := by
  rw [tossMean, Finset.expect_eq_sum_div_card,card_univ]

def claim_18 : Prop :=
  ∀ n : ℕ, (∀ w : Toss n, (adjT w).IsSymm ∧ ∀ i, adjT w i i = 0) ∧
    ∀ f : Up n → ℝ → ℝ, tossMean (fun w : Toss n => ∏ e, f e (adjT w e.val.1 e.val.2)) =
      ∏ e, ((f e 1 + f e 0) / 2)

theorem prove_claim_18 : claim_18 := by
  intro n
  constructor
  · exact fun w => ⟨(graphOf w).isSymm_adjMatrix, fun i => by simp [adjT, adj_entry]⟩
  intro f
  let g : Up n → Bool → ℝ := fun e b => f e (if b then 1 else 0)
  rw [tossMean_eq]
  simp_rw [adjT_entry]
  rw [expect_eq_sum_div_card]
  change (∑ w : Toss n, ∏ e, g e (w e)) / _ = _
  rw [← Fintype.prod_sum, card_univ, Fintype.card_fun, Finset.prod_div_distrib]
  simp [g]

def claim_19 : Prop :=
  ∀ n : ℕ, ∀ i j : Fin n, i < j →
    tossMean (fun w : Toss n => adjT w i j) = 1/2 ∧
    tossMean (fun w : Toss n => (adjT w i j ^ 2 - tossMean
      (fun v : Toss n => adjT v i j ^ 2)) ^ 2) = 1/4

theorem prove_claim_19 : claim_19 := by
  intro n i j h
  simp only [tossMean_eq]
  have hm : (𝔼 w : Toss n, adjT w i j) = 1/2 := mean_entry ⟨(i,j),h⟩
  have hp (w : Toss n) : adjT w i j ^ 2 = adjT w i j := by
    rcases adj_mem (graphOf w) i j with h|h <;> simp [adjT,h]
  refine ⟨hm,?_⟩
  simp_rw [hp, hm]
  have he (w : Toss n) : (adjT w i j - 1/2) ^ 2 = 1/4 := by
    rcases adj_mem (graphOf w) i j with h|h <;> norm_num [adjT,h]
  simp_rw [he]
  exact expect_const univ_nonempty _

def claim_20 : Prop :=
  ∀ n : ℕ, ∀ i j : Fin n, i < j → ∀ k : ℕ, 1 ≤ k →
    tossMean (fun w : Toss n => adjT w i j ^ (2*k)) = 1 / (4 : ℝ) ^ k

theorem refute_claim_20 : ¬ claim_20 := by
  intro h
  have ht := h 2 0 1 (by decide) 1 le_rfl
  have hp (w : Toss 2) : adjT w 0 1 ^ (2 * 1) = adjT w 0 1 := by
    rcases adj_mem (graphOf w) 0 1 with h|h <;> simp [adjT,h]
  simp_rw [hp, (prove_claim_19 2 0 1 (by decide)).1] at ht
  norm_num at ht

def xi (e : Up n) (w : Toss n) : ℝ := if w e then 1 else -1

def Wave (f : Toss n → ℝ) : Prop :=
  f (fun _ => true) = 1 ∧ ∀ e : Up n, (∀ w, f (turn e w) = f w) ∨
    (∀ w, f (turn e w) = - f w)

theorem wave_xi (e : Up n) : Wave (xi e) := by
  refine ⟨by simp [xi], ?_⟩
  intro r
  by_cases h : e = r
  · subst r
    right
    intro w
    cases he : w e <;> simp [xi, turn, he]
  · left; intro w; simp [xi, turn, h]

theorem Wave.mul {f g : Toss n → ℝ} (hf : Wave f) (hg : Wave g) :
    Wave fun w => f w * g w := by
  refine ⟨by simp only [hf.1, hg.1, one_mul], fun e => ?_⟩
  rcases hf.2 e with h|h <;> rcases hg.2 e with k|k
  · left; intro w; simp only [h, k]
  · right; intro w; simp only [h, k, mul_neg]
  · right; intro w; simp only [h, k, neg_mul]
  · left; intro w; simp only [h, k, neg_mul_neg]

theorem avg_cancel {f : Toss n → ℝ} {e : Up n} (h : ∀ w, f (turn e w) = - f w) :
    (𝔼 w, f w) = 0 := by
  have eq := turn_avg e f
  simp_rw [h, expect_neg_distrib] at eq
  linarith

theorem Wave.split {f : Toss n → ℝ} (hf : Wave f) :
    (∀ w, f w = 1) ∨ ∃ e, ∀ w, f (turn e w) = - f w := by
  by_cases h : ∃ e, ∀ w, f (turn e w) = - f w
  · exact Or.inr h
  have inv (e : Up n) := (hf.2 e).resolve_right (fun q => h ⟨e,q⟩)
  have hh (s : Finset (Up n)) (w : Toss n) :
      f (fun e => if e ∈ s then true else w e) = f w := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      cases he : w a
      · have ht : (fun e => if e ∈ insert a s then true else w e) =
            turn a (fun e => if e ∈ s then true else w e) := by
          funext e
          by_cases heq : e = a
          · subst e; simp [turn, ha, he]
          · simp [turn, heq]
        rw [ht, inv, ih]
      · have ht : (fun e => if e ∈ insert a s then true else w e) =
            (fun e => if e ∈ s then true else w e) := by
          funext e
          by_cases heq : e = a
          · subst e; simp [he]
          · simp [heq]
        rw [ht, ih]
  left
  intro w
  simpa [hf.1] using (hh univ w).symm

theorem Wave.avg_nonneg {f : Toss n → ℝ} (hf : Wave f) : 0 ≤ 𝔼 w, f w := by
  rcases hf.split with h|⟨e,h⟩
  · simp_rw [h, expect_const univ_nonempty]
    exact zero_le_one
  · rw [avg_cancel h]

inductive PosPoly {n : ℕ} : (Toss n → ℝ) → Prop
  | atom {f} : Wave f → PosPoly f
  | add {f g} : PosPoly f → PosPoly g → PosPoly (fun w => f w + g w)
  | scale {c : ℝ} {f} : 0 ≤ c → PosPoly f → PosPoly (fun w => c * f w)

theorem pp_const {c : ℝ} (hc : 0 ≤ c) : PosPoly (n := n) (fun _ => c) := by
  have h : Wave (n := n) (fun _ => 1) := ⟨rfl, fun _ => Or.inl fun _ => rfl⟩
  simpa only [mul_one] using PosPoly.scale hc (.atom h)

theorem PosPoly.mul {f g : Toss n → ℝ} (hf : PosPoly f) (hg : PosPoly g) :
    PosPoly (fun w => f w * g w) := by
  induction hf with
  | atom h =>
    induction hg with
    | atom k => exact .atom (h.mul k)
    | add _ _ ih ik => simp only [mul_add]; exact .add ih ik
    | scale hc _ ih => convert PosPoly.scale hc ih using 1; funext w; ring
  | add _ _ ih ik => simp only [add_mul]; exact .add ih ik
  | scale hc _ ih => simp only [mul_assoc]; exact .scale hc ih

theorem pp_sum {α : Type} {s : Finset α} {f : α → Toss n → ℝ}
    (h : ∀ i ∈ s, PosPoly (f i)) : PosPoly (fun w => ∑ i ∈ s, f i w) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact pp_const le_rfl
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact .add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem PosPoly.nonneg {f : Toss n → ℝ} (hf : PosPoly f) : 0 ≤ 𝔼 w, f w := by
  induction hf with
  | atom h => exact h.avg_nonneg
  | add _ _ ih ik => rw [expect_add_distrib]; exact add_nonneg ih ik
  | scale hc _ ih => rw [← mul_expect]; exact mul_nonneg hc ih

noncomputable def oddPart (e : Up n) (f : Toss n → ℝ) (w : Toss n) : ℝ :=
  (f w - f (turn e w)) / 2

theorem odd_eq {e : Up n} {f : Toss n → ℝ} (hf : ∀ w, f (turn e w) = -f w) :
    oddPart e f = f := by
  funext w
  unfold oddPart
  rw [hf]
  ring

theorem odd_zero {e : Up n} {f : Toss n → ℝ} (hf : ∀ w, f (turn e w) = f w) :
    oddPart e f = fun _ => 0 := by
  funext w
  simp [oddPart, hf]

theorem odd_add (e : Up n) (f g : Toss n → ℝ) (w : Toss n) :
    oddPart e (fun x => f x + g x) w = oddPart e f w + oddPart e g w := by
  unfold oddPart
  ring

theorem odd_scale (e : Up n) (c : ℝ) (f : Toss n → ℝ) (w : Toss n) :
    oddPart e (fun x => c * f x) w = c * oddPart e f w := by
  unfold oddPart
  ring

theorem PosPoly.odd {f : Toss n → ℝ} (hf : PosPoly f) (e : Up n) : PosPoly (oddPart e f) := by
  induction hf with
  | atom h =>
    rcases h.2 e with hh|hh
    · rw [odd_zero hh]
      exact pp_const le_rfl
    · rw [odd_eq hh]
      exact .atom h
  | add _ _ ih ik =>
    rw [show oddPart _ _ = _ from funext (odd_add e _ _)]
    exact .add ih ik
  | scale hc _ ih =>
    rw [show oddPart _ _ = _ from funext (odd_scale e _ _)]
    exact .scale hc ih

def PairIneq (f g : Toss n → ℝ) : Prop :=
  (𝔼 w, f w) * (𝔼 w, g w) ≤ (𝔼 w, f w * g w) ∧
  (𝔼 w, f w * g w) ≤ (𝔼 w, f w) * (𝔼 w, g w) +
    ∑ e, 𝔼 w, oddPart e f w * oddPart e g w

theorem wave_pair {f g : Toss n → ℝ} (hf : Wave f) (hg : Wave g) : PairIneq f g := by
  have hn (e : Up n) (_ : e ∈ univ) : 0 ≤ 𝔼 w, oddPart e f w * oddPart e g w :=
    (((PosPoly.atom hf).odd e).mul ((PosPoly.atom hg).odd e)).nonneg
  have hsum := sum_nonneg hn
  unfold PairIneq
  rcases hf.split with h|⟨e,h⟩
  · simp_rw [h, expect_const univ_nonempty, one_mul]
    exact ⟨le_rfl, le_add_of_nonneg_right hsum⟩
  rw [avg_cancel h, zero_mul, zero_add]
  refine ⟨(hf.mul hg).avg_nonneg, ?_⟩
  rcases hg.2 e with k|k
  · have z : (𝔼 w, f w * g w) = 0 :=
      avg_cancel (e := e) (f := fun w => f w * g w) (by
        intro w
        simp only [h, k, neg_mul])
    rw [z]
    exact hsum
  · have t := single_le_sum hn (mem_univ e)
    rw [odd_eq h, odd_eq k] at t
    exact t

theorem PairIneq.comm {f g : Toss n → ℝ} (p : PairIneq f g) : PairIneq g f := by
  unfold PairIneq at *
  simpa only [mul_comm] using p

theorem PairIneq.add {f g k : Toss n → ℝ} (hf : PairIneq f k) (hg : PairIneq g k) :
    PairIneq (fun w => f w + g w) k := by
  unfold PairIneq at *
  simp only [odd_add, add_mul, expect_add_distrib, sum_add_distrib]
  exact ⟨add_le_add hf.1 hg.1, by rw [add_add_add_comm]; exact add_le_add hf.2 hg.2⟩

theorem PairIneq.scale {f g : Toss n → ℝ} {c : ℝ} (h : PairIneq f g) (hc : 0 ≤ c) :
    PairIneq (fun w => c * f w) g := by
  unfold PairIneq at *
  simp only [odd_scale, mul_assoc, ← mul_expect, ← Finset.mul_sum, ← mul_add]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hc, mul_le_mul_of_nonneg_left h.2 hc⟩

theorem pp_pair {f g : Toss n → ℝ} (hf : PosPoly f) (hg : PosPoly g) : PairIneq f g := by
  induction hf with
  | atom h =>
    induction hg with
    | atom k => exact wave_pair h k
    | add _ _ ih ik => exact (ih.comm.add ik.comm).comm
    | scale hc _ ih => exact (ih.comm.scale hc).comm
  | add _ _ ih ik => exact ih.add ik
  | scale hc _ ih => exact ih.scale hc

theorem xi_sq (w : Toss n) (e : Up n) : xi e w ^ 2 = 1 := by
  unfold xi
  split <;> norm_num

def Tangent (f : Toss n → ℝ) (d : Up n → Toss n → ℝ) : Prop :=
  PosPoly f ∧ ∀ e, PosPoly fun w => d e w - xi e w * oddPart e f w

theorem Tangent.dpos {f : Toss n → ℝ} {d : Up n → Toss n → ℝ}
    (h : Tangent f d) (e : Up n) : PosPoly (d e) := by
  have p := (h.2 e).add ((PosPoly.atom (wave_xi e)).mul (h.1.odd e))
  simpa only [sub_add_cancel] using p

theorem tangent_const {c : ℝ} (hc : 0 ≤ c) :
    Tangent (n := n) (fun _ => c) (fun _ _ => 0) := by
  refine ⟨pp_const hc,fun e => ?_⟩
  simp only [oddPart, sub_self, zero_div, mul_zero]
  exact pp_const le_rfl

theorem tangent_xi (a : Up n) :
    Tangent (xi a) (fun e _ => if e = a then 1 else 0) := by
  refine ⟨.atom (wave_xi a), fun e => ?_⟩
  by_cases h : e = a
  · subst a
    have he : ∀ w, xi e (turn e w) = -xi e w := by
      intro w
      cases h : w e <;> simp [xi,turn,h]
    simp only [odd_eq he, ← sq, xi_sq, ↓reduceIte, sub_self]
    exact pp_const le_rfl
  · have he : ∀ w, xi a (turn e w) = xi a w := by simp [xi, turn, Ne.symm h]
    simp only [odd_zero he, h, ↓reduceIte, mul_zero, sub_self]
    exact pp_const le_rfl

theorem Tangent.add {f g : Toss n → ℝ} {d r : Up n → Toss n → ℝ}
    (h : Tangent f d) (k : Tangent g r) :
    Tangent (fun w => f w + g w) (fun e w => d e w + r e w) := by
  refine ⟨h.1.add k.1, fun e => ?_⟩
  convert (h.2 e).add (k.2 e) using 1
  funext w
  rw [odd_add]
  ring

theorem Tangent.mul {f g : Toss n → ℝ} {d r : Up n → Toss n → ℝ}
    (h : Tangent f d) (k : Tangent g r) :
    Tangent (fun w => f w * g w) (fun e w => d e w * g w + f w * r e w) := by
  refine ⟨h.1.mul k.1, fun e => ?_⟩
  have p := ((h.2 e).mul k.1).add (h.1.mul (k.2 e))
  have q := (PosPoly.atom (wave_xi e)).mul ((h.1.odd e).mul (k.1.odd e))
  convert p.add (PosPoly.scale (show (0 : ℝ) ≤ 2 by norm_num) q) using 1
  funext w
  unfold oddPart
  ring

theorem tangent_sum {α : Type} {s : Finset α} {f : α → Toss n → ℝ}
    {d : α → Up n → Toss n → ℝ} (h : ∀ i ∈ s, Tangent (f i) (d i)) :
    Tangent (fun w => ∑ i ∈ s, f i w) (fun e w => ∑ i ∈ s, d i e w) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact tangent_const le_rfl
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem tangent_ibp {f : Toss n → ℝ} {d : Up n → Toss n → ℝ} (h : Tangent f d) (e : Up n) :
    (𝔼 w, xi e w * f w) ≤ 𝔼 w, d e w := by
  have hn := (h.2 e).nonneg
  rw [expect_sub_distrib] at hn
  have eq := turn_avg e (fun w => xi e w * f w)
  have he : ∀ w, xi e (turn e w) = -xi e w := by
    intro w
    cases h : w e <;> simp [xi,turn,h]
  simp only [he, neg_mul, expect_neg_distrib] at eq
  simp only [oddPart, ← mul_div_assoc, mul_sub, ← expect_div, expect_sub_distrib] at hn
  linarith

theorem tangent_cov {f g : Toss n → ℝ} {d r : Up n → Toss n → ℝ}
    (h : Tangent f d) (k : Tangent g r) :
    (𝔼 w, f w * g w) ≤ (𝔼 w, f w) * (𝔼 w, g w) + ∑ e, 𝔼 w, d e w * r e w := by
  refine (pp_pair h.1 k.1).2.trans (add_le_add le_rfl (sum_le_sum fun e _ => ?_))
  have p := (h.2 e).mul (k.dpos e)
  have q := ((PosPoly.atom (wave_xi e)).mul (h.1.odd e)).mul (k.2 e)
  have u : PosPoly (fun w => d e w * r e w - oddPart e f w * oddPart e g w) := by
    convert p.add q using 1
    funext w
    linear_combination oddPart e f w * oddPart e g w * xi_sq w e
  have hu := u.nonneg
  rwa [expect_sub_distrib, sub_nonneg] at hu

noncomputable def signs (w : Toss n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 0 else 2 * adjT w i j - 1

theorem signs_symm (w : Toss n) (i j : Fin n) : signs w i j = signs w j i := by
  have h : adjT w i j = adjT w j i :=
    congrArg (fun B => B j i) (show (adjT w)ᵀ = adjT w from (graphOf w).isSymm_adjMatrix)
  simp only [signs, Matrix.of_apply, h, eq_comm (a := i) (b := j)]

theorem signs_diag (w : Toss n) (i : Fin n) : signs w i i = 0 := by simp [signs]

theorem signs_up (e : Up n) (w : Toss n) : signs w e.val.1 e.val.2 = xi e w := by
  simp only [signs, of_apply, e.property.ne, ↓reduceIte, adjT_entry, xi]
  split <;> norm_num

theorem signs_sq (w : Toss n) {i j : Fin n} (h : i ≠ j) : signs w i j ^ 2 = 1 := by
  rcases lt_or_gt_of_ne h with t|t
  · exact (congrArg (· ^ 2) (signs_up ⟨(i,j),t⟩ w)).trans (xi_sq _ _)
  · rw [signs_symm]
    exact (congrArg (· ^ 2) (signs_up ⟨(j,i),t⟩ w)).trans (xi_sq _ _)

noncomputable def impulse (e : Up n) (i j : Fin n) : ℝ :=
  (if i = e.val.1 ∧ j = e.val.2 then 1 else 0) + (if i = e.val.2 ∧ j = e.val.1 then 1 else 0)

theorem impulse_comm (e : Up n) (i j : Fin n) : impulse e i j = impulse e j i := by
  unfold impulse
  rw [add_comm]
  simp only [and_comm]

theorem imp_at (a e : Up n) :
    impulse e a.val.1 a.val.2 = if e = a then 1 else 0 := by
  have h : ¬ (a.val.1 = e.val.2 ∧ a.val.2 = e.val.1) := by
    rintro ⟨h1,h2⟩
    have ht := a.property
    rw [h1,h2] at ht
    exact (not_lt_of_ge e.property.le) ht
  have h' : a.val.1 = e.val.1 ∧ a.val.2 = e.val.2 ↔ e = a := by
    rw [eq_comm (a := e), Subtype.ext_iff, Prod.ext_iff]
  simp [impulse,h,h']

theorem tangent_signs (i j : Fin n) :
    Tangent (fun w => signs w i j) (fun e _ => impulse e i j) := by
  rcases lt_trichotomy i j with h|rfl|h
  · change Tangent (fun w => signs w (Prod.fst (i,j)) (Prod.snd (i,j))) _
    convert tangent_xi (n := n) ⟨(i,j),h⟩ using 1
    · exact funext (signs_up ⟨(i,j),h⟩)
    · exact funext fun e => funext fun _ => imp_at ⟨(i,j),h⟩ e
  · have ho (e : Up n) : impulse e i i = 0 := by
      have h1 := e.property.ne
      unfold impulse
      split_ifs <;> norm_num
      all_goals grind
    simp only [signs_diag, ho]
    exact tangent_const le_rfl
  · simp_rw [signs_symm _ i j, impulse_comm _ i j]
    convert tangent_xi (n := n) ⟨(j,i),h⟩ using 1
    · exact funext (signs_up ⟨(j,i),h⟩)
    · exact funext fun e => funext fun _ => imp_at ⟨(j,i),h⟩ e

theorem signs_pow_symm (w : Toss n) (p : ℕ) (i j : Fin n) :
    (signs w ^ p) i j = (signs w ^ p) j i := by
  have h : (signs w)ᵀ = signs w := by ext i j; exact signs_symm _ _ _
  exact congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B j i)
    (show (signs w ^ p)ᵀ = signs w ^ p by rw [transpose_pow, h])

noncomputable def dPower (p : ℕ) (i j : Fin n) (e : Up n) (w : Toss n) : ℝ :=
  ∑ t ∈ range p,
    ((signs w ^ t) i e.val.1 * (signs w ^ (p-1-t)) e.val.2 j +
     (signs w ^ t) i e.val.2 * (signs w ^ (p-1-t)) e.val.1 j)

theorem dPower_step (p : ℕ) (i j : Fin n) (e : Up n) (w : Toss n) :
    dPower (p+1) i j e w =
      ∑ a, (dPower p i a e w * signs w a j + (signs w ^ p) i a * impulse e a j) := by
  rw [dPower, sum_range_succ, sum_add_distrib (s := univ)]
  congr 1
  · simp only [dPower, sum_mul]
    rw [Finset.sum_comm (s := univ)]
    apply sum_congr rfl
    intro t ht
    have h : p + 1 - 1 - t = (p - 1 - t) + 1 := by simp at ht; omega
    rw [h, pow_succ]
    simp only [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]
  · simp [impulse, Matrix.one_apply, mul_add, ite_and, sum_add_distrib, mul_ite, eq_comm]

theorem tangent_power (p : ℕ) (i j : Fin n) :
    Tangent (fun w => (signs w ^ p) i j) (dPower p i j) := by
  induction p generalizing i j with
  | zero =>
    have eq : dPower 0 (n := n) i j = fun _ _ => 0 := by ext; simp [dPower]
    rw [eq]
    simp only [pow_zero]
    exact tangent_const (by simp [Matrix.one_apply]; split <;> norm_num)
  | succ p ih =>
    have h := tangent_sum (s := univ) (fun a _ => (ih i a).mul (tangent_signs a j))
    convert h using 1
    · ext w
      rw [pow_succ, Matrix.mul_apply]
    · exact funext fun e => funext (dPower_step p i j e)

theorem power_pp (p : ℕ) (i j : Fin n) : PosPoly (fun w => (signs w ^ p) i j) :=
  (tangent_power p i j).1

noncomputable def trP (p : ℕ) (w : Toss n) : ℝ := trace (signs w ^ p)
noncomputable def mom (n p : ℕ) : ℝ := 𝔼 w : Toss n, trP p w

theorem trace_pp (p : ℕ) : PosPoly (trP (n := n) p) :=
  pp_sum (s := univ) (fun i _ => power_pp p i i)

theorem mom_nn (n p : ℕ) : 0 ≤ mom n p := (trace_pp p).nonneg

theorem powers_collapse (p q : ℕ) (w : Toss n) (i j : Fin n) :
    ∑ a, (signs w ^ p) i a * (signs w ^ q) a j = (signs w ^ (p+q)) i j := by
  rw [pow_add, Matrix.mul_apply]

theorem power_contraction (p q : ℕ) (w : Toss n) (i j : Fin n) :
    ∑ a, (signs w ^ p) a i * (signs w ^ q) j a = (signs w ^ (p+q)) i j := by
  rw [← powers_collapse]
  apply sum_congr rfl
  intro a _
  rw [signs_pow_symm w p a i, signs_pow_symm w q j a]

theorem tangent_trace (p : ℕ) :
    Tangent (trP (n := n) p)
      (fun e w => (2 * p : ℝ) * (signs w ^ (p-1)) e.val.1 e.val.2) := by
  have h := tangent_sum (n := n) (s := univ) (fun i _ => tangent_power p i i)
  convert h using 1
  · rfl
  funext e w
  simp only [dPower]
  rw [Finset.sum_comm]
  have e1 (t : ℕ) (ht : t ∈ range p) : t + (p - 1 - t) = p - 1 := by
    simp at ht; omega
  symm
  calc
    _ = ∑ _ ∈ range p, (2 : ℝ) * (signs w ^ (p-1)) e.val.1 e.val.2 := by
      apply sum_congr rfl
      intro t ht
      rw [sum_add_distrib, power_contraction, power_contraction, e1 t ht,
        signs_pow_symm w (p-1) e.val.2 e.val.1, two_mul]
    _ = _ := by simp; ring

theorem sum_half_le {f : Fin n × Fin n → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∑ e : Up n, f e.val ≤ ∑ i : Fin n, ∑ j, f (i,j) := by
  rw [← Fintype.sum_prod_type,
    ← Fintype.sum_subtype_add_sum_subtype (fun p : Fin n × Fin n => p.1 < p.2) f]
  exact le_add_of_nonneg_right (sum_nonneg fun e _ => hf e.val)

theorem summed_contract (p q : ℕ) (w : Toss n) :
    ∑ i, ∑ j, (signs w ^ p) i j * (signs w ^ q) i j = trP (p+q) w := by
  unfold trP
  rw [Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [diag_apply, ← powers_collapse]
  apply sum_congr rfl
  intro j _
  rw [signs_pow_symm w q i j]

theorem sum_half_mom (p q : ℕ) :
    (∑ e : Up n, 𝔼 w, (signs w ^ p) e.val.1 e.val.2 *
      (signs w ^ q) e.val.1 e.val.2) ≤ mom n (p+q) := by
  have h := sum_half_le (n := n)
    (f := fun ij => 𝔼 w, (signs w ^ p) ij.1 ij.2 * (signs w ^ q) ij.1 ij.2)
    (fun ij => ((power_pp p _ _).mul (power_pp q _ _)).nonneg)
  refine h.trans_eq ?_
  simp only [← expect_sum_comm, summed_contract, mom]

theorem tr_cov (n p q : ℕ) :
    (𝔼 w : Toss n, trP p w * trP q w) ≤ mom n p * mom n q +
      (4 * p * q : ℝ) * mom n (p - 1 + (q - 1)) := by
  have h := tangent_cov (tangent_trace (n := n) p) (tangent_trace q)
  apply h.trans
  apply add_le_add le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_half_mom (n := n) (p - 1) (q - 1)) (by positivity : (0 : ℝ) ≤ 4*p*q))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro e _
  rw [mul_expect]
  apply expect_le_expect
  intro w _
  exact le_of_eq (by ring)

noncomputable def splinter (k : ℕ) (i j : Fin n) (w : Toss n) : ℝ :=
  ∑ t ∈ range (k+1),
    ((signs w ^ t) i j * (signs w ^ (k-t)) i j +
     (signs w ^ t) i i * (signs w ^ (k-t)) j j)

theorem split_ibp (k : ℕ) (i j : Fin n) :
    (𝔼 w, signs w i j * (signs w ^ (k+1)) i j) ≤ 𝔼 w, splinter k i j w := by
  rcases lt_trichotomy i j with h|rfl|h
  · let e : Up n := ⟨(i,j),h⟩
    have eq1 : (fun w => signs w i j) = xi e := funext (signs_up e)
    have eq2 : dPower (k+1) i j e = splinter k i j := by
      funext w
      simp only [dPower, splinter, Nat.add_sub_cancel, e]
      apply sum_congr rfl
      intro t _
      rw [add_comm]
    have hk := tangent_ibp (tangent_power (k+1) i j) e
    rw [eq2, ← eq1] at hk
    exact hk
  · simp only [signs_diag, zero_mul, expect_const univ_nonempty]
    have pp : PosPoly (splinter k i i) :=
      pp_sum (s := range (k+1)) fun t _ =>
        ((power_pp t i i).mul (power_pp (k-t) i i)).add
          ((power_pp t i i).mul (power_pp (k-t) i i))
    exact pp.nonneg
  · let e : Up n := ⟨(j,i),h⟩
    have eq1 : (fun w => signs w i j) = xi e :=
      funext fun w => (signs_symm w i j).trans (signs_up e w)
    have eq2 : dPower (k+1) i j e = splinter k i j := by
      funext w
      simp only [dPower, splinter, Nat.add_sub_cancel, e]
    have hk := tangent_ibp (tangent_power (k+1) i j) e
    rw [eq2, ← eq1] at hk
    exact hk

theorem split_total (k : ℕ) (w : Toss n) :
    ∑ i, ∑ j, splinter k i j w =
      ∑ t ∈ range (k+1), (trP k w + trP t w * trP (k-t) w) := by
  simp only [splinter]
  simp_rw [Finset.sum_comm (s := (univ : Finset (Fin n))) (t := range (k+1))]
  apply sum_congr rfl
  intro t ht
  simp only [sum_add_distrib, summed_contract, Nat.add_sub_of_le (show t ≤ k by
    simpa using ht)]
  congr 1
  unfold trP
  simp [Matrix.trace, sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem moment_step (n k : ℕ) :
    mom n (k+2) ≤ ∑ t ∈ range (k+1), (mom n k + mom n t * mom n (k-t) +
        (4 * t * (↑(k-t) : ℝ)) * mom n (t-1 + (k-t-1))) := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) fun j _ => split_ibp (n := n) k i j)
  simp only [← expect_sum_comm, split_total] at h
  have eq (w : Toss n) :
      ∑ i, ∑ j, signs w i j * (signs w ^ (k+1)) i j = trP (k+2) w := by
    simpa only [pow_one, show 1 + (k+1) = k+2 by omega] using summed_contract 1 (k+1) w
  simp_rw [eq, expect_sum_comm, expect_add_distrib] at h
  refine le_trans h (sum_le_sum ?_)
  intro t _
  rw [add_assoc]
  exact add_le_add le_rfl (tr_cov n t (k-t))

def complementEquiv (n : ℕ) : Toss n ≃ Toss n :=
  Function.Involutive.toPerm (fun w e => !(w e)) (by intro w; ext; simp)

theorem sign_flip (w : Toss n) : signs (complementEquiv n w) = - signs w := by
  have hup (e : Up n) :
      signs (complementEquiv n w) e.val.1 e.val.2 = - signs w e.val.1 e.val.2 := by
    rw [signs_up, signs_up]
    change (if !(w e) then (1 : ℝ) else -1) = - (if w e then 1 else -1)
    cases w e <;> norm_num
  ext i j
  rw [Matrix.neg_apply]
  rcases lt_trichotomy i j with h|rfl|h
  · exact hup ⟨(i,j),h⟩
  · simp [signs_diag]
  · rw [signs_symm _ i j, signs_symm w i j]
    exact hup ⟨(j,i),h⟩

theorem mom_odd (n k : ℕ) : mom n (2*k+1) = 0 := by
  have r := avg_reindex (complementEquiv n) (trP (2*k+1))
  have eq (w : Toss n) : trP (2*k+1) (complementEquiv n w) = - trP (2*k+1) w := by
    rw [trP, sign_flip, Odd.neg_pow (show Odd (2*k+1) from ⟨k,rfl⟩), trace_neg, trP]
  simp_rw [eq, expect_neg_distrib] at r
  unfold mom
  linarith

theorem mom_zero (n : ℕ) : mom n 0 = (n : ℝ) := by
  simp [mom, trP, expect_const univ_nonempty]

noncomputable def catR (k : ℕ) : ℝ := catalan k

theorem cat_zero : catR 0 = 1 := by simp [catR]

theorem cat_step (k : ℕ) :
    catR (k+1) = ∑ i ∈ range (k+1), catR i * catR (k-i) := by
  unfold catR
  rw [catalan_succ, ← Fin.sum_univ_eq_sum_range]
  push_cast
  rfl

theorem cat_nn (k : ℕ) : 0 ≤ catR k := Nat.cast_nonneg _

theorem cat_mono : Monotone catR := by
  apply monotone_nat_of_le_succ
  intro k
  rw [cat_step]
  have h := single_le_sum (f := fun i => catR i * catR (k-i))
    (fun i _ => mul_nonneg (cat_nn _) (cat_nn _)) (mem_range.mpr (Nat.lt_succ_self k))
  simpa [cat_zero] using h

theorem cat_four (k : ℕ) : catR k ≤ 4 ^ k := by
  unfold catR
  exact_mod_cast (show catalan k ≤ 4 ^ k by
    rw [catalan_eq_centralBinom_div]
    exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow k))

theorem sum_evens {f : ℕ → ℝ} (k : ℕ) (hf : ∀ t < k, f (2*t+1) = 0) :
    ∑ i ∈ range (2*k+1), f i = ∑ t ∈ range (k+1), f (2*t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ _ (k+1), hf k (by omega), ih (fun t ht => hf t (by omega)),
      add_zero, show 2*k+1+1 = 2*(k+1) by omega]

theorem mom_conv (n k : ℕ) :
    ∑ t ∈ range (2*k+1), mom n t * mom n (2*k-t) =
    ∑ t ∈ range (k+1), mom n (2*t) * mom n (2*(k-t)) := by
  rw [sum_evens k (by intro t _; rw [mom_odd, zero_mul])]
  simp [Nat.mul_sub_left_distrib]

noncomputable def errM (K : ℕ) : ℝ :=
  (2 * (K : ℝ) + 1) * (1 + 4 * (2 * K + 1) ^ 2)

theorem errM_nn (K : ℕ) : 0 ≤ errM K := by unfold errM; positivity

theorem mom_upper_ind {K n : ℕ} {r : ℝ} (hn : 0 < n)
    (hr : (n : ℝ) + errM K ≤ r) (k : ℕ) (hk : k ≤ K) :
    mom n (2*k) ≤ (n : ℝ) * catR k * r ^ k := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1 : 1 ≤ r := by linarith [errM_nn K]
  have hr0 : 0 ≤ r := by linarith
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [mom_zero,cat_zero]
    | succ k =>
      let B := (n : ℝ) * catR (k+1) * r ^ k
      have hB : 0 ≤ B := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cat_nn _)) (by positivity)
      have small (t : ℕ) (ht : t ≤ 2*k) : mom n t ≤ B := by
        rcases Nat.even_or_odd t with ⟨u,hu⟩|⟨u,hu⟩
        · rw [show t = 2*u by omega]
          refine (ih u (by omega) (by omega)).trans ?_
          exact mul_le_mul (mul_le_mul_of_nonneg_left (cat_mono (by omega : u ≤ k+1))
            (Nat.cast_nonneg _)) (pow_le_pow_right₀ hr1 (by omega : u ≤ k))
            (by positivity) (mul_nonneg (Nat.cast_nonneg _) (cat_nn _))
        · rw [hu, mom_odd]
          exact hB
      have hc : ∑ t ∈ range (2*k+1), mom n t * mom n (2*k-t) ≤ n * B := by
        rw [mom_conv]
        unfold B
        rw [cat_step, Finset.mul_sum, sum_mul, Finset.mul_sum]
        apply sum_le_sum
        intro t ht
        have ht' : t ≤ k := by simpa using ht
        refine (mul_le_mul (ih t (by omega) (by omega))
          (ih (k-t) (by omega) (by omega)) (mom_nn _ _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cat_nn _)) (by positivity))).trans_eq ?_
        have eq : r ^ t * r ^ (k-t) = r ^ k := by rw [← pow_add, Nat.add_sub_of_le ht']
        linear_combination (n : ℝ)^2 * catR t * catR (k-t) * eq
      have he : (∑ t ∈ range (2*k+1), (mom n (2*k) + (4 * t * (↑(2*k-t) : ℝ)) *
            mom n (t-1 + (2*k-t-1)))) ≤ errM K * B := by
        let v := 2 * (K : ℝ) + 1
        have hv : 0 ≤ v := by unfold v; positivity
        calc
          _ ≤ ∑ _ ∈ range (2*k+1), (1 + 4 * v ^ 2) * B := by
            refine sum_le_sum fun t ht => ?_
            have ht' : t ≤ 2*k := by simpa using ht
            have ht1 : (t : ℝ) ≤ v := by unfold v; exact_mod_cast (show t ≤ 2*K+1 by omega)
            have ht2 : (↑(2*k-t) : ℝ) ≤ v := by
              unfold v; exact_mod_cast (show 2*k-t ≤ 2*K+1 by omega)
            have hh : (4 * t * (↑(2*k-t) : ℝ)) ≤ 4 * v ^ 2 := by
              rw [sq, ← mul_assoc]
              gcongr
            rw [add_mul, one_mul]
            exact add_le_add (small _ le_rfl) (mul_le_mul hh (small _ (by omega))
              (mom_nn _ _) (by positivity))
          _ = ((2*k+1 : ℕ) : ℝ) * ((1 + 4 * v ^ 2) * B) := by simp
          _ ≤ v * ((1 + 4 * v ^ 2) * B) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            unfold v
            exact_mod_cast (show 2*k+1 ≤ 2*K+1 by omega)
          _ = errM K * B := by unfold errM v; ring
      rw [Nat.mul_succ]
      refine (moment_step n (2*k)).trans ?_
      rw [sum_add_distrib, sum_add_distrib]
      rw [sum_add_distrib] at he
      have f : (n + errM K) * B ≤ r * B := mul_le_mul_of_nonneg_right hr hB
      have g : r * B = (n : ℝ) * catR (k+1) * r ^ (k+1) := by unfold B; ring
      rw [← g]
      rw [add_mul] at f
      linarith only [hc,he,f]

noncomputable def restrictS (s : Finset (Fin n)) (w : Toss n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i ∈ s ∧ j ∈ s then signs w i j else 0

theorem restrict_diag (s : Finset (Fin n)) (w : Toss n) (i : Fin n) :
    restrictS s w i i = 0 := by simp [restrictS, signs_diag]

theorem restrict_pp (s : Finset (Fin n)) (i j : Fin n) :
    PosPoly (fun w => restrictS s w i j) := by
  by_cases h : i ∈ s ∧ j ∈ s
  · simp only [restrictS, of_apply, ite_eq_left h]
    exact (tangent_signs i j).1
  · simp only [restrictS, of_apply, ite_eq_right h]
    exact pp_const le_rfl

theorem rpow_pp (s : Finset (Fin n)) (k : ℕ) (i j : Fin n) :
    PosPoly (fun w => (restrictS s w ^ k) i j) := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero]
    exact pp_const (by simp [Matrix.one_apply]; split <;> norm_num)
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact pp_sum fun a _ => (ih i a).mul (restrict_pp s a j)

theorem avoid_row (s : Finset (Fin n)) (w : Toss n) (i j : Fin n) (h : j ≠ i)
    (a : Fin n) :
    restrictS s w j a =
      (if a = i then restrictS s w j i else 0) + restrictS (s.erase i) w j a := by
  by_cases ha : a = i
  · subst a; simp [restrictS]
  · simp [restrictS,ha,h]

theorem avoid_col (s : Finset (Fin n)) (w : Toss n) (i j : Fin n) :
    restrictS (s.erase i) w j i = 0 := by simp [restrictS]

theorem avoid_expansion (s : Finset (Fin n)) (w : Toss n) (i : Fin n)
    (k : ℕ) (j : Fin n) (h : j ≠ i) :
    (restrictS s w ^ (k+1)) j i =
    ∑ t ∈ range (k+1), ((restrictS (s.erase i) w ^ t * restrictS s w) j i *
      (restrictS s w ^ (k-t)) i i) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' _ (k+1), Matrix.mul_apply]
    conv_lhs => arg 2; ext a; rw [avoid_row s w i j h, add_mul]
    rw [sum_add_distrib]
    rw [sum_range_succ' _ (k+1)]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte, pow_zero,
      one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [add_comm]
    congr 1
    calc
      _ = ∑ a, restrictS (s.erase i) w j a *
          ∑ t ∈ range (k+1), ((restrictS (s.erase i) w ^ t * restrictS s w) a i *
            (restrictS s w ^ (k-t)) i i) := by
        apply sum_congr rfl
        intro a _
        by_cases ha : a = i
        · subst a; rw [avoid_col]; simp
        · rw [ih a ha]
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro t _
        rw [pow_succ' _ t, Matrix.mul_assoc, Matrix.mul_apply, sum_mul]
        simp only [mul_assoc]

noncomputable def trip (s : Finset (Fin n)) (i j a : Fin n) (k t : ℕ) (w : Toss n) : ℝ :=
  restrictS s w i j * (restrictS (s.erase i) w ^ t) j a *
    restrictS s w a i * (restrictS s w ^ (k-t)) i i

theorem trip_nn (s : Finset (Fin n)) (i j a : Fin n) (k t : ℕ) :
    0 ≤ 𝔼 w, trip s i j a k t w :=
  ((((restrict_pp s i j).mul (rpow_pp (s.erase i) t j a)).mul
    (restrict_pp s a i)).mul (rpow_pp s (k-t) i i)).nonneg

theorem trips_decomp (s : Finset (Fin n)) (i : Fin n) (k : ℕ) (w : Toss n) :
    (restrictS s w ^ (k+2)) i i =
      ∑ t ∈ range (k+1), ∑ j, ∑ a, trip s i j a k t w := by
  rw [pow_succ' _ (k+1), Matrix.mul_apply, Finset.sum_comm (s := range (k+1))]
  apply sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j; simp [restrict_diag, trip]
  rw [avoid_expansion s w i k j h, Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  rw [Matrix.mul_apply, sum_mul, Finset.mul_sum]
  simp only [trip, mul_assoc]

noncomputable def diagMean (s : Finset (Fin n)) (i : Fin n) (k : ℕ) : ℝ :=
  𝔼 w : Toss n, (restrictS s w ^ k) i i

theorem diagMean_nn (s : Finset (Fin n)) (i : Fin n) (k : ℕ) : 0 ≤ diagMean s i k :=
  (rpow_pp s k i i).nonneg

theorem trip_diag {s : Finset (Fin n)} {i j : Fin n} (hi : i ∈ s)
    (hj : j ∈ s.erase i) (k t : ℕ) :
    diagMean (s.erase i) j t * diagMean s i (k-t) ≤ 𝔼 w, trip s i j j k t w := by
  have h := (pp_pair (rpow_pp (s.erase i) t j j) (rpow_pp s (k-t) i i)).1
  apply h.trans_eq
  apply expect_congr rfl
  intro w _
  obtain ⟨hne,hs⟩ := mem_erase.mp hj
  unfold trip
  have h1 : restrictS s w i j = signs w j i := by simp [restrictS,hi,hs,signs_symm w i j]
  have h2 : restrictS s w j i = signs w j i := by simp [restrictS,hi,hs]
  rw [h1,h2]
  have e := signs_sq w hne
  linear_combination -(restrictS (s.erase i) w ^ t) j j * (restrictS s w ^ (k-t)) i i * e

theorem diag_recur {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) (k : ℕ) :
    ∑ r ∈ range (k+1), ∑ j ∈ s.erase i,
      diagMean (s.erase i) j (2*r) * diagMean s i (2*(k-r)) ≤
      diagMean s i (2*(k+1)) := by
  unfold diagMean
  rw [Nat.mul_succ]
  simp_rw [trips_decomp, expect_sum_comm]
  let u : ℕ ↪ ℕ := ⟨fun r => 2*r, fun _ _ h => by simpa using h⟩
  have sub : (range (k+1)).map u ⊆ range (2*k+1) := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := mem_map.mp ht
    change 2*r ∈ _
    simp at hr ⊢
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun t _ _ =>
    sum_nonneg fun j _ => sum_nonneg fun a _ => trip_nn s i j a (2*k) t)
  rw [sum_map]
  apply sum_le_sum
  intro r _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (s.erase i))
    fun j _ _ => sum_nonneg fun a _ => trip_nn s i j a (2*k) (u r))
  apply sum_le_sum
  intro j hj
  rw [Nat.mul_sub_left_distrib]
  exact (trip_diag hi hj (2*k) (2*r)).trans (single_le_sum
    (fun a _ => trip_nn s i j a (2*k) (2*r)) (mem_univ j))

theorem diag_lower (b k : ℕ) (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s)
    (hs : b + k ≤ s.card) : catR k * (b : ℝ) ^ k ≤ diagMean s i (2*k) := by
  induction k using Nat.strong_induction_on generalizing s i with
  | ind k ih =>
    cases k with
    | zero => simp [cat_zero, diagMean, expect_const univ_nonempty]
    | succ k =>
      apply le_trans _ (diag_recur hi k)
      rw [cat_step, sum_mul]
      apply sum_le_sum
      intro r hr
      have hr' : r ≤ k := by simpa using hr
      have hc := card_erase_of_mem hi
      have hb : (b : ℝ) ≤ (s.erase i).card := by
        exact_mod_cast (show b ≤ (s.erase i).card by omega)
      let F := catR r * (b : ℝ) ^ r * (catR (k-r) * (b : ℝ) ^ (k-r))
      have hf : 0 ≤ F :=
        mul_nonneg (mul_nonneg (cat_nn _) (by positivity)) (mul_nonneg (cat_nn _) (by positivity))
      have hpow : (b : ℝ) ^ r * (b : ℝ) ^ (k-r) = b ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hr']
      calc
        _ = (b : ℝ) * F := by
          unfold F
          rw [pow_succ]
          linear_combination -catR r * catR (k-r) * b * hpow
        _ ≤ (s.erase i).card * F := mul_le_mul_of_nonneg_right hb hf
        _ = ∑ _ ∈ s.erase i, F := by simp
        _ ≤ _ := by
          refine sum_le_sum fun j hj => ?_
          exact mul_le_mul (ih r (by omega) _ j hj (by omega))
            (ih (k-r) (by omega) _ i hi (by omega)) (mul_nonneg (cat_nn _) (by positivity))
            (diagMean_nn _ _ _)

theorem mom_lower (n k : ℕ) (h : k ≤ n) :
    (n : ℝ) * catR k * ((n : ℝ) - k) ^ k ≤ mom n (2*k) := by
  · have h0 : ∀ w : Toss n, restrictS univ w = signs w := fun w => by
      ext i j; simp [restrictS]
    rw [mom, show (n : ℝ) - k = ↑(n-k) by rw [Nat.cast_sub h]]
    simp only [trP, Matrix.trace, diag_apply, expect_sum_comm]
    rw [mul_assoc]
    calc
      _ = ∑ _ : Fin n, catR k * (↑(n-k) : ℝ) ^ k := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        simpa only [diagMean,h0] using
          diag_lower (n-k) k univ i (mem_univ _) (by simp [h])


open Filter Topology

abbrev Trial := Σ n, Toss n

noncomputable def miss {α : Type} [Fintype α] (P : α → Prop) : ℝ :=
  𝔼 x, (if P x then (0 : ℝ) else 1)

theorem miss_le {α : Type} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    miss Q ≤ miss P := by
  apply expect_le_expect
  intro x _
  split_ifs <;> norm_num
  grind

theorem miss_subadd {α : Type} [Fintype α] (P Q : α → Prop) :
    miss (fun x => P x ∧ Q x) ≤ miss P + miss Q := by
  unfold miss
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  split_ifs <;> norm_num
  tauto

def typical : Filter Trial where
  sets := {s | ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, miss (fun w : Toss n => (⟨n,w⟩ : Trial) ∈ s) ≤ δ}
  univ_sets := by
    intro δ hδ
    exact Eventually.of_forall fun n => by simp [miss,expect_const univ_nonempty,hδ.le]
  sets_of_superset := by
    intro s t hs hst δ hδ
    filter_upwards [hs δ hδ] with n hn
    exact (miss_le fun _ h => hst h).trans hn
  inter_sets := by
    intro s t hs ht δ hδ
    filter_upwards [hs (δ/2) (half_pos hδ), ht (δ/2) (half_pos hδ)] with n hn hm
    exact (miss_subadd (fun w : Toss n => (⟨n,w⟩ : Trial) ∈ s)
      (fun w : Toss n => (⟨n,w⟩ : Trial) ∈ t)).trans ((add_le_add hn hm).trans_eq (add_halves _))

theorem typical_intro {P : Trial → Prop}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, miss (fun w : Toss n => P ⟨n,w⟩) ≤ δ) :
    ∀ᶠ z in typical, P z := h

theorem size_tends : Tendsto (fun z : Trial => z.1) typical atTop := by
  apply tendsto_atTop.mpr
  intro k
  apply typical_intro
  intro δ hδ
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [miss,hn,expect_const univ_nonempty,hδ.le]

theorem real_size_tends : Tendsto (fun z : Trial => (z.1 : ℝ)) typical atTop :=
  tendsto_natCast_atTop_atTop.comp size_tends

theorem size_positive : ∀ᶠ z in typical, 0 < z.1 :=
  size_tends.eventually (eventually_gt_atTop 0)

theorem typical_neBot : typical.NeBot := by
  rw [Filter.neBot_iff]
  intro hb
  have h : ∀ᶠ _z in typical, False := by rw [hb]; simp
  have h' : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, miss (fun _ : Toss n => False) ≤ δ := h
  obtain ⟨n, hn⟩ := (h' (1/2) (by norm_num)).exists
  norm_num [miss,expect_const univ_nonempty] at hn

theorem mean_sq_limit {F : Trial → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => 𝔼 w : Toss n, (F ⟨n,w⟩ - a) ^ 2) atTop (𝓝 0)) :
    Tendsto F typical (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  apply typical_intro
  intro δ hδ
  filter_upwards [h.eventually (gt_mem_nhds (by positivity : 0 < δ * ε ^ 2))] with n hn
  rw [← mul_le_mul_iff_left₀ (by positivity : 0 < ε^2), miss, expect_mul]
  refine le_trans (expect_le_expect ?_) (le_of_lt hn)
  intro w _
  rw [Real.dist_eq]
  split
  · rw [zero_mul]; positivity
  · rename_i hle
    rw [one_mul, ← sq_abs (F ⟨n,w⟩ - a)]
    exact pow_le_pow_left₀ hε.le (le_of_not_gt hle) _

theorem scaled_even (k : ℕ) :
    Tendsto (fun n : ℕ => mom n (2*k) / ((n : ℝ) * n ^ k)) atTop (𝓝 (catR k)) := by
  have h0 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - (k : ℝ) / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (k : ℝ))).div_atTop h0)
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) + errM k / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := errM k)).div_atTop h0)
  have h3 := (h1.pow k).const_mul (catR k)
  have h4 := (h2.pow k).const_mul (catR k)
  rw [one_pow,mul_one] at h3 h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h4 ?_ ?_
  · filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 0] with n h hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (mom_lower n k h) (by positivity))
    rw [← div_self hn', ← sub_div, div_pow]
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    refine le_trans (div_le_div_of_nonneg_right
      (mom_upper_ind hn le_rfl k le_rfl) (by positivity)) (le_of_eq ?_)
    rw [← div_self hn', ← add_div, div_pow]
    field_simp

noncomputable def normDen (n p : ℕ) : ℝ := n * (Real.sqrt n) ^ p
noncomputable def momentGoal (p : ℕ) := if Even p then catR (p/2) else (0 : ℝ)

theorem den_even (n k : ℕ) : normDen n (2*k) = (n : ℝ) * n ^ k := by
  rw [normDen, pow_mul, Real.sq_sqrt (by positivity)]

theorem goal_even (k : ℕ) : momentGoal (2*k) = catR k := by simp [momentGoal]

theorem goal_odd (k : ℕ) : momentGoal (2*k+1) = 0 := by simp [momentGoal]

theorem scaled_limit (p : ℕ) :
    Tendsto (fun n : ℕ => mom n p / normDen n p) atTop (𝓝 (momentGoal p)) := by
  rcases Nat.even_or_odd p with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show p = 2*k by omega, goal_even]
    simp_rw [den_even]
    exact scaled_even k
  · rw [hk, goal_odd]
    simp only [mom_odd, zero_div]
    exact tendsto_const_nhds

theorem cov_limit (p : ℕ) :
    Tendsto (fun n : ℕ => 4 * (p : ℝ) * p * mom n (p-1 + (p-1)) / normDen n p ^ 2)
      atTop (𝓝 0) := by
  cases p with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, ← two_mul (k)]
    have ht := ((scaled_even k).const_mul (4 * (↑(k+1) : ℝ) * ↑(k+1))).div_atTop
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp
    have h : normDen n (k+1) ^ 2 = (n : ℝ) ^ 2 * (n * n ^ k : ℝ) := by
      rw [normDen, mul_pow, ← pow_mul, mul_comm (k+1) 2, pow_mul, Real.sq_sqrt (by positivity)]
      ring
    rw [h]
    ring

noncomputable def tMoment (p : ℕ) (z : Trial) : ℝ := trP p z.2 / normDen z.1 p

theorem moment_converges (p : ℕ) : Tendsto (tMoment p) typical (𝓝 (momentGoal p)) := by
  apply mean_sq_limit
  have he := (cov_limit p).add (((scaled_limit p).sub_const (momentGoal p)).pow 2)
  norm_num at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall (fun n => expect_nonneg fun _ _ => sq_nonneg _)) ?_
  refine Eventually.of_forall fun n => ?_
  let d := normDen n p
  let a := momentGoal p
  have iden (w : Toss n) :
      (tMoment p ⟨n,w⟩ - a) ^ 2 = trP p w * trP p w / d ^ 2 -
        2 * a * (trP p w / d) + a ^ 2 := by unfold tMoment; dsimp [d]; ring
  change (𝔼 w : Toss n, (tMoment p ⟨n,w⟩ - a) ^ 2) ≤ _
  simp_rw [iden, expect_add_distrib, expect_sub_distrib, expect_const univ_nonempty,
    ← expect_div, ← mul_expect, ← expect_div]
  have h := div_le_div_of_nonneg_right (tr_cov n p p) (sq_nonneg d)
  change (𝔼 w : Toss n, trP p w * trP p w) / d ^ 2 -
    2 * a * (mom n p / d) + a ^ 2 ≤ _
  refine (add_le_add (sub_le_sub h le_rfl) le_rfl).trans_eq ?_
  dsimp [a,d]
  ring

theorem herm_signs (w : Toss n) : (signs w).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [signs_symm w j i]

noncomputable def eigS (w : Toss n) (i : Fin n) : ℝ := (herm_signs w).eigenvalues i

theorem trace_eig_power {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) (p : ℕ) :
    trace (A ^ p) = ∑ i, h.eigenvalues i ^ p := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  simp

theorem trP_eq (p : ℕ) (w : Toss n) : trP p w = ∑ i, eigS w i ^ p :=
  trace_eig_power (herm_signs w) p

theorem ev_moment_bound (w : Toss n) (i : Fin n) (k : ℕ) :
    |eigS w i| ^ (2*k) ≤ trP (2*k) w := by
  rw [trP_eq, Even.pow_abs (even_two_mul k)]
  exact single_le_sum (fun j _ => Even.pow_nonneg (even_two_mul k) _) (mem_univ i)

def SpectralBox (r : ℝ) (w : Toss n) : Prop :=
  ∀ i, |eigS w i| ≤ r * Real.sqrt n

theorem box_probability {r s : ℝ} (hr : 0 < r) {n k : ℕ} (hn : 0 < n)
    (hs : (n : ℝ) + errM k ≤ n * s) :
    miss (fun w : Toss n => SpectralBox r w) ≤ n * (4 * s / r ^ 2) ^ k := by
  have hn' : (0 : ℝ) < n := by positivity
  have hs0 : 0 < s := pos_of_mul_pos_right ((add_pos_of_pos_of_nonneg hn' (errM_nn k)).trans_le hs) hn'.le
  have ht : 0 < (r * Real.sqrt n) ^ (2*k) := by positivity
  rw [← mul_le_mul_iff_left₀ ht, miss, expect_mul]
  calc
    _ ≤ mom n (2*k) := by
      apply expect_le_expect
      intro w _
      split
      · rw [zero_mul, trP_eq]
        exact sum_nonneg fun _ _ => Even.pow_nonneg (even_two_mul k) _
      · rename_i h
        unfold SpectralBox at h
        push Not at h
        obtain ⟨i,hi⟩ := h
        rw [one_mul]
        exact (pow_le_pow_left₀ (by positivity) hi.le _).trans (ev_moment_bound w i k)
    _ ≤ (n : ℝ) * catR k * (n * s) ^ k := mom_upper_ind hn hs k le_rfl
    _ ≤ (n : ℝ) * (4 : ℝ) ^ k * (n * s) ^ k := by gcongr; exact cat_four k
    _ = _ := by
      rw [pow_mul (r * _), mul_pow r, Real.sq_sqrt (by positivity), div_pow]
      field_simp
      ring

theorem err_le_cube {k : ℕ} (h : 1 ≤ k) : errM k ≤ 111 * (k : ℝ) ^ 3 := by
  have h' : (1 : ℝ) ≤ k := by exact_mod_cast h
  have ht : 2 * (k : ℝ) + 1 ≤ 3*k := by linarith
  calc
    _ ≤ (3*k : ℝ) * (k ^ 2 + 4 * (3*k : ℝ) ^ 2) := by
      unfold errM
      gcongr
      nlinarith
    _ = _ := by ring

theorem fourth_interval (n : ℕ) :
    ∃ k : ℕ, k ^ 4 ≤ n ∧ n < (k+1) ^ 4 := by
  have h : ∃ k : ℕ, n < k ^ 4 :=
    ⟨n+1, lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by decide) _)⟩
  have he := Nat.find_spec h
  cases hv : Nat.find h with
  | zero => rw [hv] at he; simp at he
  | succ k =>
    refine ⟨k, le_of_not_gt (Nat.find_min h (show k < Nat.find h by omega)), ?_⟩
    rwa [hv] at he

theorem size_moment_choice {s q δ : ℝ} (hs : 1 < s) (hq0 : 0 ≤ q) (hq : q < 1)
    (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, (n : ℝ) + errM k ≤ n * s ∧ n * q ^ k ≤ δ := by
  have hx : ∀ᶠ k : ℕ in atTop, 111 / (s-1) ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hy : ∀ᶠ k : ℕ in atTop, (k : ℝ)^4 * q^k < δ / 16 :=
    (tendsto_pow_const_mul_const_pow_of_lt_one 4 hq0 hq).eventually
      (gt_mem_nhds (by positivity))
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp ((hx.and hy).and (eventually_ge_atTop 1))
  filter_upwards [eventually_ge_atTop (k₀^4)] with n hn
  obtain ⟨k,hk,ht⟩ := fourth_interval n
  have hl : k₀ ≤ k := by
    by_contra! h
    have hc : (k+1)^4 ≤ k₀^4 := by gcongr; omega
    omega
  obtain ⟨⟨h1,h2⟩,h3⟩ := hk₀ k hl
  refine ⟨k,?_,?_⟩
  · have h4 := (div_le_iff₀ (by linarith : 0 < s-1)).mp h1
    have h5 : (k : ℝ)^4 ≤ n := by exact_mod_cast hk
    have h6 : errM k ≤ (n : ℝ) * (s-1) := by
      calc
        _ ≤ 111 * (k : ℝ)^3 := err_le_cube h3
        _ ≤ ((k : ℝ) * (s-1)) * k ^ 3 := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = (k : ℝ)^4 * (s-1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by linarith)
    linarith
  · have h4 : (1 : ℝ) ≤ k := by exact_mod_cast h3
    have h5 : (n : ℝ) ≤ 16 * (k : ℝ)^4 := by
      calc
        _ ≤ ((k : ℝ)+1)^4 := by exact_mod_cast ht.le
        _ ≤ (2 * (k : ℝ)) ^ 4 := by gcongr; linarith
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_right h5 (pow_nonneg hq0 k)).trans (by linarith)

theorem typical_box {r : ℝ} (hr : 2 < r) : ∀ᶠ z in typical, SpectralBox r z.2 := by
  let s := (1 + r^2 / 4) / 2
  have hs : 1 < s := by unfold s; nlinarith
  have hr0 : 0 < r := by linarith
  have hq : 4*s / r^2 < 1 := by
    rw [div_lt_iff₀ (by positivity : 0 < r^2)]
    unfold s
    nlinarith
  refine typical_intro fun δ hδ => ?_
  filter_upwards [size_moment_choice hs (by have := zero_lt_one.trans hs; positivity) hq hδ,
    eventually_gt_atTop 0] with n h hn
  obtain ⟨k,hk,hp⟩ := h
  exact (box_probability hr0 hn hk).trans hp

theorem energy_herm {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) :
    energy A = ∑ i, |h.eigenvalues i| := by
  rw [energy, ← Fin.sum_univ_eq_sum_range, Finset.sum_eq_multiset_sum,
    Finset.sum_eq_multiset_sum, herm_sv h]

theorem top_herm {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) (hn : 0 < n)
    {r : ℝ} (hr : ∀ i, |h.eigenvalues i| ≤ r) : sv A 0 ≤ r := by
  have hx : sv A 0 ∈ univ.val.map (fun i : Fin n => sv A i) :=
    Multiset.mem_map.mpr ⟨⟨0,hn⟩, by simp, rfl⟩
  rw [herm_sv h] at hx
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hx
  exact hi ▸ hr i

theorem star_real (U : Matrix (Fin n) (Fin n) ℝ) : star U = Uᵀ := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

theorem diag_test {B : Matrix (Fin n) (Fin n) ℝ} (h : B.IsHermitian)
    (U : Matrix (Fin n) (Fin n) ℝ) (hu : U * Uᵀ = 1) :
    ∑ i, |(Uᵀ * B * U) i i| ≤ energy B := by
  let V : Matrix (Fin n) (Fin n) ℝ := h.eigenvectorUnitary
  let W := Vᵀ * U
  have hv : Vᵀ * V = 1 := by rw [← star_real]; exact h.eigenvectorUnitary.property.1
  have hw : W * Wᵀ = 1 := by
    unfold W
    rw [transpose_mul, transpose_transpose, ← mul_assoc, mul_assoc _ U, hu, mul_one, hv]
  have hb : Uᵀ * B * U = Wᵀ * diagonal h.eigenvalues * W := by
    conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply, star_real]
    change Uᵀ * (V * diagonal h.eigenvalues * Vᵀ) * U = _
    unfold W
    rw [transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [hb, energy_herm h]
  calc
    _ ≤ ∑ i, ∑ j, |h.eigenvalues j| * (W j i) ^ 2 := by
      apply sum_le_sum
      intro i _
      rw [Matrix.mul_apply]
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      apply sum_congr rfl
      intro j _
      rw [Matrix.mul_diagonal, transpose_apply, abs_mul, abs_mul]
      rw [← sq_abs (W j i)]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro j _
      have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) hw
      simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at e
      rw [← Finset.mul_sum, show ∑ i, W j i ^ 2 = 1 by simpa [sq] using e, mul_one]

theorem diag_own {B : Matrix (Fin n) (Fin n) ℝ} (h : B.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := h.eigenvectorUnitary
    ∑ i, |(Uᵀ * B * U) i i| = energy B := by
  have q := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, star_real] at q
  dsimp only
  rw [q,energy_herm h]
  simp

theorem trace_change (B U : Matrix (Fin n) (Fin n) ℝ) (hu : U * Uᵀ = 1) :
    ∑ i, (Uᵀ * B * U) i i = trace B := by
  change trace (Uᵀ * B * U) = _
  rw [trace_mul_cycle, hu, one_mul]

noncomputable def onesM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1

theorem diag_onesM (U : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (Uᵀ * onesM n * U) i i = (∑ j, U j i) ^ 2 := by
  simp [Matrix.mul_apply, onesM, sq, Finset.mul_sum]

theorem adj_eq_sign (w : Toss n) :
    (2 : ℝ) • adjT w = signs w + onesM n - 1 := by
  ext i j
  by_cases h : i = j
  · subst j; simp [signs_diag, onesM, adjT, adj_entry]
  · simp [signs, h, onesM]

theorem adjHerm (w : Toss n) : (adjT w).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
  exact (graphOf w).isSymm_adjMatrix

noncomputable def diagEnergy (B U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, |(Uᵀ * B * U) i i|

theorem diag_gap (w : Toss n) (u : Matrix.unitaryGroup (Fin n) ℝ) :
    |2 * diagEnergy (adjT w) u - diagEnergy (signs w) u| ≤ 2 * (n : ℝ) := by
  let U : Matrix (Fin n) (Fin n) ℝ := u
  have hu : U * Uᵀ = 1 := by rw [← star_real]; exact u.property.2
  have hv : Uᵀ * U = 1 := by rw [← star_real]; exact u.property.1
  have e : (2 : ℝ) • (Uᵀ * adjT w * U) =
      Uᵀ * signs w * U + Uᵀ * onesM n * U - 1 := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, adj_eq_sign, Matrix.mul_sub, Matrix.mul_add,
      mul_one, Matrix.sub_mul, Matrix.add_mul, hv]
  unfold diagEnergy
  rw [Finset.mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ((Uᵀ * onesM n * U) i i + 1) := by
      apply sum_le_sum
      intro i _
      have a := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) e
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply,
        Matrix.one_apply_eq] at a
      have t : 0 ≤ (Uᵀ * onesM n * U) i i := by rw [diag_onesM]; positivity
      rw [← abs_of_pos (show (0 : ℝ) < 2 by norm_num), ← abs_mul]
      refine (abs_abs_sub_abs_le _ _).trans ?_
      change |2 * (Uᵀ * adjT w * U) i i - (Uᵀ * signs w * U) i i| ≤ _
      rw [abs_le]
      constructor <;> linarith
    _ = _ := by
      rw [sum_add_distrib, trace_change _ _ hu]
      simp [Matrix.trace,onesM]; ring

theorem energy_gap (w : Toss n) :
    |2 * energy (adjT w) - energy (signs w)| ≤ 2 * (n : ℝ) := by
  have h1 := (abs_le.mp (diag_gap w (adjHerm w).eigenvectorUnitary)).2
  have h2 := (abs_le.mp (diag_gap w (herm_signs w).eigenvectorUnitary)).1
  have hu {B : Matrix (Fin n) (Fin n) ℝ} (h : B.IsHermitian) :
      (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    rw [← star_real]; exact h.eigenvectorUnitary.property.2
  have h3 := diag_test (herm_signs w) _ (hu (adjHerm w))
  have h4 := diag_test (adjHerm w) _ (hu (herm_signs w))
  unfold diagEnergy at h1 h2
  rw [diag_own (adjHerm w)] at h1
  rw [diag_own (herm_signs w)] at h2
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h3,h4]

noncomputable def eu (x : Fin n → ℝ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖

theorem eu_nn (x : Fin n → ℝ) : 0 ≤ eu x := norm_nonneg _

theorem eu_sq (x : Fin n → ℝ) : eu x ^ 2 = x ⬝ᵥ x := by
  simp [eu, EuclideanSpace.norm_sq_eq, dotProduct, sq_abs, ← sq]

theorem eu_smul (a : ℝ) (x : Fin n → ℝ) : eu (a • x) = |a| * eu x := by
  simp [eu,WithLp.toLp_smul,norm_smul]

theorem eu_add (x y : Fin n → ℝ) : eu (x+y) ≤ eu x + eu y := by
  unfold eu
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem eu_sub (x y : Fin n → ℝ) : eu (x-y) ≤ eu x + eu y := by
  unfold eu
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

theorem gram_eu (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (B * Bᴴ) *ᵥ x = eu (Bᴴ *ᵥ x) ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, eu_sq, conjTranspose_eq_transpose_of_trivial,
    mulVec_transpose]

theorem op_eu {B : Matrix (Fin n) (Fin n) ℝ} (h : B.IsHermitian) (x : Fin n → ℝ) :
    eu (B *ᵥ x) ≤ sv B 0 * eu x := by
  have hp := rayleigh B x
  rw [gram_eu, h.eq] at hp
  apply le_of_sq_le_sq _ (mul_nonneg (sv_nonneg _ _) (eu_nn x))
  rwa [mul_pow, eu_sq x]

theorem ones_eu (x : Fin n → ℝ) : eu (onesM n *ᵥ x) ≤ n * eu x := by
  apply le_of_sq_le_sq _ (mul_nonneg (Nat.cast_nonneg _) (eu_nn x))
  rw [eu_sq, mul_pow, eu_sq]
  have hs := sq_sum_le_card_mul_sum_sq (s := univ) (f := x)
  rw [card_univ, Fintype.card_fin] at hs
  simpa [dotProduct, onesM, Matrix.mulVec, sq, ← mul_assoc] using
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)

theorem eu_bound (w : Toss n) (x : Fin n → ℝ) :
    2 * eu (adjT w *ᵥ x) ≤ (sv (signs w) 0 + 1) * eu x + eu (onesM n *ᵥ x) := by
  have eq := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => eu (B *ᵥ x)) (adj_eq_sign w)
  simp only [smul_mulVec, eu_smul, sub_mulVec, add_mulVec, one_mulVec,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at eq
  rw [eq]
  refine (eu_sub _ _).trans ?_
  have h := eu_add (signs w *ᵥ x) (onesM n *ᵥ x)
  linarith only [h, op_eu (herm_signs w) x]

noncomputable def gVec (B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : Fin n → ℝ :=
  ⇑((isHermitian_mul_conjTranspose_self B).eigenvectorBasis (eigIndex n j))

theorem gram_vec (B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (B * Bᴴ) *ᵥ gVec B j = (sv B j ^ 2) • gVec B j := by
  rw [sv_sq_fin]
  exact (isHermitian_mul_conjTranspose_self B).mulVec_eigenvectorBasis _

theorem gVec_norm (B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : eu (gVec B j) = 1 :=
  (isHermitian_mul_conjTranspose_self B).eigenvectorBasis.orthonormal.1 (eigIndex n j)

theorem gVec_orth (B : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (h : i ≠ j) :
    gVec B i ⬝ᵥ gVec B j = 0 := by
  have hh := (isHermitian_mul_conjTranspose_self B).eigenvectorBasis.orthonormal.inner_eq_zero
    (show eigIndex n j ≠ eigIndex n i from (eigIndex n).injective.ne h.symm)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hh
  exact hh

theorem sv_action {B : Matrix (Fin n) (Fin n) ℝ} (h : B.IsHermitian) (j : Fin n) :
    eu (B *ᵥ gVec B j) = sv B j := by
  have e := gram_eu B (gVec B j)
  rw [gram_vec, dotProduct_smul, ← eu_sq, gVec_norm, smul_eq_mul, one_pow, mul_one,
    h.eq] at e
  exact (sq_eq_sq₀ (eu_nn _) (sv_nonneg _ _)).mp e.symm

theorem rank_one_kernel (B : Matrix (Fin n) (Fin n) ℝ) (h : B.IsHermitian) (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ, 0 < eu x ∧ onesM n *ᵥ x = 0 ∧ sv B 1 * eu x ≤ eu (B *ᵥ x) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let u := gVec B i
  let v := gVec B j
  have hu : u ⬝ᵥ u = 1 := by rw [← eu_sq, show eu u = 1 from gVec_norm B i, one_pow]
  have hv : v ⬝ᵥ v = 1 := by rw [← eu_sq, show eu v = 1 from gVec_norm B j, one_pow]
  have huv : u ⬝ᵥ v = 0 := gVec_orth B (show i ≠ j by simp [i,j,Fin.ext_iff])
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  by_cases hz : ∑ a, v a = 0
  · refine ⟨v, by rw [show eu v = 1 from gVec_norm B j]; norm_num, ?_, ?_⟩
    · ext
      simp [onesM,Matrix.mulVec,dotProduct,hz]
    · rw [show eu v = 1 from gVec_norm B j, mul_one]
      exact (sv_action h j).symm.le
  let a := ∑ k, v k
  let b := ∑ k, u k
  let x := a • u - b • v
  have hx : eu x ^ 2 = a ^ 2 + b ^ 2 := by
    rw [eu_sq]
    unfold x
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hu,hv,huv,hvu]
    ring
  have he : eu (B *ᵥ x) ^ 2 = a ^ 2 * sv B 0 ^ 2 + b ^ 2 * sv B 1 ^ 2 := by
    have hq := gram_eu B x
    conv_rhs at hq => rw [h.eq]
    rw [← hq]
    have h1 : (B * Bᴴ) *ᵥ u = (sv B 0 ^ 2) • u := gram_vec B i
    have h2 : (B * Bᴴ) *ᵥ v = (sv B 1 ^ 2) • v := gram_vec B j
    unfold x
    rw [mulVec_sub, mulVec_smul, mulVec_smul, h1, h2]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hu,hv,huv,hvu]
    ring
  refine ⟨x, ?_, ?_, ?_⟩
  · have ha : a ≠ 0 := hz
    nlinarith [eu_nn x,sq_pos_of_ne_zero ha,sq_nonneg b]
  · ext
    simp [onesM,Matrix.mulVec,dotProduct,x, sum_sub_distrib, ← Finset.mul_sum, a, b, mul_comm]
  · apply le_of_sq_le_sq _ (eu_nn _)
    rw [he, mul_pow, hx, mul_add]
    have h0 : sv B 1 ≤ sv B 0 := sv_antitone B (by decide : 0 ≤ (1 : ℕ))
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sv_nonneg _ _) h0 2)
      (sq_nonneg a)]

theorem top_adj (w : Toss n) (hn : 0 < n) :
    2 * sv (adjT w) 0 ≤ sv (signs w) 0 + 1 + n := by
  let j : Fin n := ⟨0,hn⟩
  have h := eu_bound w (gVec (adjT w) j)
  have h1 := ones_eu (gVec (adjT w) j)
  rw [gVec_norm, mul_one] at h1
  rw [sv_action (adjHerm w), gVec_norm, mul_one] at h
  exact h.trans (add_le_add le_rfl h1)

theorem second_adj (w : Toss n) (hn : 2 ≤ n) :
    2 * sv (adjT w) 1 ≤ sv (signs w) 0 + 1 := by
  obtain ⟨x,hx,h0,hm⟩ := rank_one_kernel _ (adjHerm w) hn
  have h := eu_bound w x
  rw [h0, show eu (0 : Fin n → ℝ) = 0 by simp [eu], add_zero] at h
  rw [← mul_le_mul_iff_left₀ hx, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)).trans h

theorem mass_gap (w : Toss n) :
    |2 * mass (adjT w) - ((n : ℝ) ^ 2 - n)| ≤ (n : ℝ) * sv (signs w) 0 := by
  let x : Fin n → ℝ := fun _ => 1
  let y := signs w *ᵥ x
  have ex : eu x ^ 2 = n := by rw [eu_sq]; simp [dotProduct,x]
  have ey : eu y ≤ sv (signs w) 0 * eu x := op_eu (herm_signs w) x
  have eb : |∑ i, y i| ≤ (n : ℝ) * sv (signs w) 0 := by
    apply le_of_sq_le_sq _ (mul_nonneg (Nat.cast_nonneg _) (sv_nonneg _ _))
    rw [sq_abs]
    have hs := sq_sum_le_card_mul_sum_sq (s := univ) (f := y)
    rw [card_univ, Fintype.card_fin] at hs
    have e : ∑ i, y i ^ 2 = eu y ^ 2 := by rw [eu_sq]; simp [dotProduct,sq]
    rw [e] at hs
    have h := pow_le_pow_left₀ (eu_nn _) ey 2
    rw [mul_pow, ex] at h
    exact hs.trans ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans_eq (by ring))
  have t := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => ∑ i, (B *ᵥ x) i) (adj_eq_sign w)
  simp only [smul_mulVec, sub_mulVec, add_mulVec, one_mulVec, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, smul_eq_mul, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum] at t
  have hm : ∑ i, (adjT w *ᵥ x) i = mass (adjT w) := by
    unfold adjT
    rw [mass_eq_sum (adj_nonneg _), Finset.sum_comm]
    simp [Matrix.mulVec, dotProduct, x]
  have hj : ∑ i, (onesM n *ᵥ x) i = (n : ℝ)^2 := by
    simp [onesM, Matrix.mulVec, dotProduct,x,sq]
  rw [hm,hj,show ∑ i, x i = (n : ℝ) by simp [x]] at t
  have hh : 2 * mass (adjT w) - ((n : ℝ)^2 - n) = ∑ i, y i := by unfold y; linarith only [t]
  rwa [hh]

theorem inv_size : Tendsto (fun z : Trial => 1 / (z.1 : ℝ)) typical (𝓝 0) :=
  tendsto_const_nhds.div_atTop real_size_tends

theorem inv_root : Tendsto (fun z : Trial => 1 / Real.sqrt z.1) typical (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp real_size_tends)

theorem linear_loss :
    Tendsto (fun z : Trial => (sv (signs z.2) 0 + 1) / z.1) typical (𝓝 0) := by
  have ht := (inv_root.const_mul 3).add inv_size
  norm_num at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun z => div_nonneg (add_nonneg (sv_nonneg _ _) zero_le_one)
      (Nat.cast_nonneg _))) ?_
  filter_upwards [size_positive,typical_box (r := 3) (by norm_num)] with z hn h
  have hb := top_herm (herm_signs z.2) hn h
  calc
    _ ≤ (3 * Real.sqrt z.1 + 1) / (z.1 : ℝ) := by gcongr
    _ = _ := by
      have hh : Real.sqrt z.1 ^ 2 = z.1 := Real.sq_sqrt (by positivity)
      field_simp
      nlinarith

theorem trace_limit :
    Tendsto (fun z : Trial => trSq (adjT z.2) / (z.1 : ℝ) ^ 2) typical (𝓝 (1/2)) := by
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub linear_loss).div_const 2
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add linear_loss).div_const 2
  rw [sub_zero] at h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  all_goals
    filter_upwards [size_positive] with z hn
    have h := abs_le.mp (mass_gap z.2)
    have e : trSq (adjT z.2) = mass (adjT z.2) := adj_trace _
    rw [e]
    field_simp
    linarith [h.1,h.2,Nat.cast_nonneg (α := ℝ) z.1]

theorem top_limit :
    Tendsto (fun z : Trial => sv (adjT z.2) 0 / (z.1 : ℝ)) typical (𝓝 (1/2)) := by
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add linear_loss).div_const 2
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' trace_limit h2 ?_ ?_
  · filter_upwards [size_positive] with z hn
    have ht : mass (adjT z.2) / Real.sqrt ((z.1 : ℝ) * z.1) ≤ sv (adjT z.2) 0 :=
      top_lb (adj_nonneg _) hn hn
    rw [← sq,Real.sqrt_sq (by positivity)] at ht
    rw [show trSq (adjT z.2) = mass (adjT z.2) from adj_trace _,sq, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right ht (by positivity)
  · filter_upwards [size_positive] with z hn
    have h := top_adj z.2 hn
    field_simp
    linarith

theorem second_limit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in typical, sv (adjT z.2) 1 < (1+ε) * Real.sqrt z.1 := by
  filter_upwards [typical_box (r := 2 + ε) (by linarith),
    size_tends.eventually (eventually_ge_atTop 2),
    (Real.tendsto_sqrt_atTop.comp real_size_tends).eventually
      (eventually_gt_atTop (1 / ε))] with z hb hn ht
  have h := top_herm (herm_signs z.2) (by omega) hb
  change 1 / ε < Real.sqrt z.1 at ht
  rw [div_lt_iff₀ hε] at ht
  nlinarith only [second_adj z.2 hn, h, ht]

def claim_21 : Prop :=
  Tendsto (fun z : Trial => sv (adjT z.2) 0 / (z.1 : ℝ)) typical (𝓝 (1/2)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ z in typical, sv (adjT z.2) 1 < (1+ε) * Real.sqrt z.1

theorem prove_claim_21 : claim_21 := ⟨top_limit, second_limit⟩

noncomputable def tailM (w : Toss n) : ℝ := trSq (adjT w) - sv (adjT w) 0 ^ 2
noncomputable def lowM (w : Toss n) : ℝ := sv (adjT w) 0 + tailM w / sv (adjT w) 1
noncomputable def n32 (n : ℕ) : ℝ := (n : ℝ) * Real.sqrt n

theorem residual_limit :
    Tendsto (fun z : Trial => tailM z.2 / (z.1 : ℝ)^2) typical (𝓝 (1/4)) := by
  have h := trace_limit.sub (top_limit.pow 2)
  rw [show (1 : ℝ)/2 - (1/2)^2 = 1/4 by norm_num] at h
  simpa only [tailM,sub_div,div_pow] using h

theorem km_upper_whp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in typical, energy (adjT z.2) < (1/2+ε) * n32 z.1 := by
  filter_upwards [size_positive,
    (Real.tendsto_sqrt_atTop.comp real_size_tends).eventually
      (eventually_gt_atTop (1 / (2*ε)))] with z hn ht
  change 1 / (2*ε) < Real.sqrt z.1 at ht
  rw [div_lt_iff₀ (by positivity : 0 < 2*ε)] at ht
  have hu : energy (adjT z.2) ≤ absBound z.1 z.1 1 :=
    absolute_upper hn hn (adj_nonneg _) (adj_le_one _) zero_le_one
  refine hu.trans_lt ?_
  rw [abs_graph,n32]
  nlinarith only [mul_lt_mul_of_pos_left ht (by positivity : (0 : ℝ) < z.1)]

theorem random_chain (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in typical,
      0 < sv (adjT z.2) 1 ∧ lowM z.2 ≤ energy (adjT z.2) ∧
      sv (adjT z.2) 0 + tailM z.2 / ((1+ε) * Real.sqrt z.1) < lowM z.2 ∧
      (1/4-ε) * n32 z.1 < sv (adjT z.2) 0 + tailM z.2 / ((1+ε) * Real.sqrt z.1) := by
  have hr : (1/4-ε)*(1+ε) < (1/4 : ℝ) := by nlinarith
  filter_upwards [size_positive,second_limit ε hε,residual_limit.eventually
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 1/4)),residual_limit.eventually (lt_mem_nhds hr)]
    with z hn hs hp hlow
  change 0 < tailM z.2 / (z.1 : ℝ)^2 at hp
  change (1/4-ε)*(1+ε) < tailM z.2 / (z.1 : ℝ)^2 at hlow
  have hpos : 0 < tailM z.2 := by
    rw [lt_div_iff₀ (by positivity), zero_mul] at hp
    exact hp
  have h1 : 0 < sv (adjT z.2) 1 := by
    have h := tail_le hn (adjT z.2)
    apply lt_of_le_of_ne (sv_nonneg _ _)
    intro hz
    rw [← hz, zero_mul] at h
    exact hpos.not_ge h
  refine ⟨h1, lower_bound hn _ h1.ne', add_lt_add_right (div_lt_div_of_pos_left hpos h1 hs) _,
    lt_of_lt_of_le ?_ (le_add_of_nonneg_left (sv_nonneg _ _))⟩
  rw [lt_div_iff₀ (by positivity), n32]
  rw [lt_div_iff₀ (by positivity)] at hlow
  have hq : Real.sqrt z.1 ^ 2 = z.1 := Real.sq_sqrt (by positivity)
  calc
    _ = (1/4-ε)*(1+ε)*(z.1 : ℝ)^2 := by
      linear_combination (1/4-ε) * (1+ε) * z.1 * hq
    _ < _ := hlow

def claim_22 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ z in typical,
    energy (adjT z.2) < (1/2+ε) * n32 z.1 ∧
    (1/4-ε) * n32 z.1 < sv (adjT z.2) 0 + tailM z.2 / ((1+ε) * Real.sqrt z.1) ∧
    sv (adjT z.2) 0 + tailM z.2 / ((1+ε) * Real.sqrt z.1) < energy (adjT z.2)

theorem prove_claim_22 : claim_22 := by
  intro ε hε
  filter_upwards [km_upper_whp ε hε, random_chain ε hε] with z hu h
  exact ⟨hu,h.2.2.2,h.2.2.1.trans_le h.2.1⟩

open MeasureTheory

noncomputable def wt (x : ℝ) : ℝ := Real.sqrt (1-x^2)
noncomputable def arc (x : ℝ) : ℝ := wt x ^ 3
noncomputable def sint (f : ℝ → ℝ) : ℝ := 2/Real.pi * ∫ x in (-1 : ℝ)..1, f (2*x) * wt x

theorem wt_cont : Continuous wt := by unfold wt; fun_prop

theorem arc_cont : Continuous arc := wt_cont.pow 3

theorem arc_deriv {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt arc (-3*x*wt x) x := by
  have ht : 0 < 1 - x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]
  have he : HasDerivAt (fun t : ℝ => 1-t^2) (-2*x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 2) using 1
    norm_num
  convert (he.sqrt ht.ne').pow 3 using 1
  · rfl
  unfold wt
  norm_num
  field_simp

theorem arc_integral :
    (∫ x in (0 : ℝ)..1, x*wt x) = 1/3 := by
  have hc : Continuous (fun x => x * wt x) := continuous_id.mul wt_cont
  have h : (∫ x in (0 : ℝ)..1, (-3 : ℝ) * (x*wt x)) = arc 1 - arc 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      arc_cont.continuousOn _ ((continuous_const.mul hc).intervalIntegrable _ _)
    intro x hx
    change HasDerivAt arc (-3 * (x * wt x)) x
    rw [← mul_assoc]
    exact arc_deriv ⟨by linarith [hx.1],hx.2⟩
  rw [intervalIntegral.integral_const_mul, show arc 1 = 0 by norm_num [arc, wt],
    show arc 0 = 1 by norm_num [arc,wt]] at h
  linarith

theorem abs_arc_integral : (∫ x in (-1 : ℝ)..1, |x| * wt x) = 2/3 := by
  have hc : Continuous (fun x : ℝ => |x| * wt x) := continuous_id.abs.mul wt_cont
  have hr : (∫ x in (0 : ℝ)..1, |x| * wt x) = 1/3 := by
    rw [← arc_integral]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only [abs_of_nonneg hx.1]
  have hl := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (fun x => |x| * wt x)
  have hw (x : ℝ) : wt (-x) = wt x := by simp [wt]
  simp only [abs_neg, hw, neg_zero] at hl
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1), ← hl, hr]
  norm_num

def claim_23 : Prop :=
  2 / Real.pi * (∫ x in (-1 : ℝ)..1, |x| * Real.sqrt (1-x^2)) = 4 / (3 * Real.pi)

theorem prove_claim_23 : claim_23 := by
  change 2 / Real.pi * (∫ x in (-1 : ℝ)..1, |x| * wt x) = _
  rw [abs_arc_integral]
  ring

theorem cat_ratio (k : ℕ) :
    ((k : ℝ) + 2) * catR (k+1) = 2 * (2 * k + 1 : ℝ) * catR k := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  have e : ((k : ℝ) + 1) * ((k+1+1 : ℝ) * catR (k+1)) =
      2 * (2*k+1 : ℝ) * ((k+1 : ℝ) * catR k) := by
    unfold catR
    exact_mod_cast h
  apply mul_left_cancel₀ (by positivity : (k : ℝ)+1 ≠ 0)
  linear_combination e

noncomputable def arcMoment (k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x^(2*k) * wt x

theorem moment_deriv (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => t^(2*k+1) * arc t)
      ((2*k+1 : ℝ) * (x^(2*k) * wt x) - (2*k+4 : ℝ) * (x^(2*(k+1)) * wt x)) x := by
  have hg : arc x = (1-x^2)*wt x := by
    unfold arc
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, show wt x ^ 2 = 1-x^2 from
      Real.sq_sqrt (by nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)])]
  convert ((hasDerivAt_id' x).pow (2*k+1)).mul (arc_deriv hx) using 1
  simp only [Pi.pow_apply]
  rw [hg, Nat.add_sub_cancel, Nat.mul_succ, pow_add x (2*k) 2, pow_succ x (2*k)]
  push_cast
  ring

theorem arcMoment_step (k : ℕ) :
    (2*k+4 : ℝ) * arcMoment (k+1) = (2*k+1 : ℝ) * arcMoment k := by
  let f := fun x : ℝ => x^(2*k+1) * arc x
  let g := fun k : ℕ => fun x : ℝ => x^(2*k) * wt x
  have hc : Continuous f := (continuous_id.pow _).mul arc_cont
  have hg (j : ℕ) : Continuous (g j) := (continuous_id.pow _).mul wt_cont
  have h : (∫ x in (-1 : ℝ)..1, (2*k+1 : ℝ) * g k x - (2*k+4 : ℝ) * g (k+1) x) =
      f 1 - f (-1) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      hc.continuousOn (fun _ hx => moment_deriv k hx)
    exact ((continuous_const.mul (hg k)).sub (continuous_const.mul (hg (k+1)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (f := fun x => (2*k+1 : ℝ)*g k x)
        (g := fun x => (2*k+4 : ℝ)*g (k+1) x) ((continuous_const.mul (hg k)).intervalIntegrable _ _)
        ((continuous_const.mul (hg (k+1))).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show f 1 = 0 by simp [f,arc,wt], show f (-1) = 0 by norm_num [f,arc,wt], sub_self] at h
  exact (sub_eq_zero.mp h).symm

theorem circle_moment_even (k : ℕ) :
    2 / Real.pi * (2 : ℝ) ^ (2*k) * arcMoment k = catR k := by
  induction k with
  | zero =>
    have he : arcMoment 0 = Real.pi / 2 := by
      simpa [arcMoment,wt] using integral_sqrt_one_sub_sq
    rw [he,cat_zero]; field_simp
    norm_num
  | succ k ih =>
    apply mul_left_cancel₀ (by positivity : 0 ≠ (2*k+4 : ℝ)).symm
    rw [Nat.mul_succ, pow_add]
    have h := arcMoment_step k
    have l := cat_ratio k
    rw [← ih] at l
    linear_combination (2 / Real.pi * (2 : ℝ) ^ (2*k) * 4) * h - 2 * l

theorem sint_power (k : ℕ) : sint (fun t => t^k) = momentGoal k := by
  rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
  · rw [show k = 2*j by omega, goal_even, ← circle_moment_even j]
    unfold sint arcMoment
    simp only [mul_pow, mul_assoc, intervalIntegral.integral_const_mul]
  · rw [hj,goal_odd]
    have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
      (fun x : ℝ => (2*x)^(2*j+1) * wt x)
    have he (x : ℝ) : wt (-x) = wt x := by simp [wt]
    simp only [mul_neg, Odd.neg_pow (show Odd (2*j+1) from ⟨j,rfl⟩), neg_mul, he, neg_neg,
      intervalIntegral.integral_neg] at h
    have h0 : (∫ x in (-1 : ℝ)..1, (2*x)^(2*j+1) * wt x) = 0 := by linarith
    rw [sint, h0, mul_zero]

theorem sint_linear (c : ℝ) (f : ℝ → ℝ) :
    sint (fun t => c * f t) = c * sint f := by
  unfold sint
  simp only [mul_assoc, intervalIntegral.integral_const_mul]
  ring

theorem sint_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sint (fun t => f t + g t) = sint f + sint g := by
  have hc {h : ℝ → ℝ} (hh : Continuous h) :
      IntervalIntegrable (fun x => h (2*x) * wt x) volume (-1) 1 :=
    ((hh.comp (continuous_const.mul continuous_id)).mul wt_cont).intervalIntegrable _ _
  unfold sint
  simp only [add_mul, intervalIntegral.integral_add (hc hf) (hc hg), mul_add]

noncomputable def emp (f : ℝ → ℝ) (z : Trial) : ℝ :=
  (∑ i, f (eigS z.2 i / Real.sqrt z.1)) / (z.1 : ℝ)

theorem emp_monomial (k : ℕ) (a : ℝ) (z : Trial) :
    emp (fun t => a * t^k) z = a * tMoment k z := by
  rw [emp, tMoment, normDen, trP_eq]
  simp only [div_pow, ← Finset.mul_sum, ← Finset.sum_div]
  ring

theorem empirical_poly (P : ℝ[X]) :
    Tendsto (emp (fun t => P.eval t)) typical (𝓝 (sint fun t => P.eval t)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    rw [sint_add (by fun_prop) (by fun_prop)]
    refine (hp.add hq).congr' (Eventually.of_forall fun z => ?_)
    simp only [emp, sum_add_distrib, add_div]
  | monomial k a =>
    simp only [eval_monomial]
    rw [sint_linear a (fun t => t^k), sint_power]
    exact ((moment_converges k).const_mul a).congr'
      (Eventually.of_forall fun z => (emp_monomial k a z).symm)

theorem sint_one : sint (fun _ => 1) = 1 := by
  simpa [goal_even, momentGoal, cat_zero] using sint_power 0

theorem sint_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Set.Icc (-3 : ℝ) 3, f x ≤ g x) :
    sint f ≤ sint g := by
  have hc {u : ℝ → ℝ} (hu : Continuous u) :
      IntervalIntegrable (fun x => u (2*x) * wt x) volume (-1) 1 :=
    ((hu.comp (continuous_const.mul continuous_id)).mul wt_cont).intervalIntegrable _ _
  unfold sint
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on (by norm_num) (hc hf) (hc hg)
  intro x hx
  apply mul_le_mul_of_nonneg_right (h _ ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  exact Real.sqrt_nonneg _

theorem sint_offset {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    sint (fun x => f x + c) = sint f + c := by
  have h : sint (fun _ => c) = c := by
    simpa [sint_one] using sint_linear c (fun _ => 1)
  rw [sint_add hf continuous_const,h]

theorem emp_mono {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (-3 : ℝ) 3, f x ≤ g x) :
    ∀ᶠ z in typical, emp f z ≤ emp g z := by
  filter_upwards [size_positive, typical_box (r := 3) (by norm_num)] with z hn hz
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  apply h
  have ht := abs_le.mp (hz i)
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith [ht.1]),
    (div_le_iff₀ (by positivity)).mpr ht.2⟩

theorem emp_offset (f : ℝ → ℝ) (c : ℝ) {z : Trial} (hn : 0 < z.1) :
    emp (fun x => f x + c) z = emp f z + c := by
  unfold emp
  rw [sum_add_distrib, add_div]
  simp
  field_simp

theorem empirical_cont {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (emp f) typical (𝓝 (sint f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn (-3) 3 f hf.continuousOn (ε/3) hδ
  let g := fun x => P.eval x
  have hg : Continuous g := by unfold g; fun_prop
  have h1 (x) (hx : x ∈ Set.Icc (-3 : ℝ) 3) : f x ≤ g x + ε/3 := by
    unfold g
    linarith [(abs_lt.mp (hP x hx)).1]
  have h2 (x) (hx : x ∈ Set.Icc (-3 : ℝ) 3) : g x ≤ f x + ε/3 := by
    unfold g
    linarith [(abs_lt.mp (hP x hx)).2]
  have q1 := sint_mono hf (hg.add continuous_const) h1
  have q2 := sint_mono hg (hf.add continuous_const) h2
  change sint f ≤ sint (fun x => g x + ε/3) at q1
  change sint g ≤ sint (fun x => f x + ε/3) at q2
  rw [sint_offset hg] at q1
  rw [sint_offset hf] at q2
  have hp : Tendsto (emp g) typical (𝓝 (sint g)) := empirical_poly P
  filter_upwards [size_positive, emp_mono (f := f) (g := fun x => g x + ε/3) h1,
    emp_mono (f := g) (g := fun x => f x + ε/3) h2,
    Metric.tendsto_nhds.mp hp _ hδ] with z hn hu hv he
  rw [emp_offset _ _ hn] at hu hv
  rw [Real.dist_eq, abs_lt] at he ⊢
  constructor <;> linarith

theorem sint_abs : sint (fun x => |x|) = 8 / (3 * Real.pi) := by
  unfold sint
  simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num), mul_assoc,
    intervalIntegral.integral_const_mul, abs_arc_integral]
  ring

theorem emp_abs_eq (z : Trial) :
    emp (fun x => |x|) z = energy (signs z.2) / n32 z.1 := by
  unfold emp n32
  rw [energy_herm (herm_signs z.2)]
  simp only [eigS, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    ← Finset.sum_div, div_mul_eq_div_div]
  ring

theorem sign_energy_limit :
    Tendsto (fun z : Trial => energy (signs z.2) / n32 z.1) typical (𝓝 (8 / (3 * Real.pi))) := by
  have h := empirical_cont (f := fun x => |x|) continuous_id.abs
  rw [sint_abs] at h
  exact h.congr' (Eventually.of_forall emp_abs_eq)

theorem n32pos (hn : 0 < n) : 0 < n32 n := by unfold n32; positivity

theorem random_energy_limit :
    Tendsto (fun z : Trial => energy (adjT z.2) / n32 z.1) typical
      (𝓝 (4 / (3 * Real.pi))) := by
  have h1 := (sign_energy_limit.div_const 2).sub inv_root
  have h2 := (sign_energy_limit.div_const 2).add inv_root
  rw [sub_zero,show (8 / (3 * Real.pi) : ℝ) / 2 = 4/(3*Real.pi) by ring] at h1
  rw [add_zero,show (8 / (3 * Real.pi) : ℝ) / 2 = 4/(3*Real.pi) by ring] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  all_goals
    filter_upwards [size_positive] with z hn
    have he := abs_le.mp (energy_gap z.2)
    unfold n32
    field_simp
    linarith [he.1, he.2]

def claim_24 : Prop :=
  Tendsto (fun z : Trial => energy (adjT z.2) / Real.sqrt z.1 / z.1)
    typical (𝓝 (2 / Real.pi * ∫ x in (-1 : ℝ)..1, |x| * Real.sqrt (1-x^2))) ∧
  Tendsto (fun z : Trial => energy (adjT z.2) / n32 z.1) typical (𝓝 (4 / (3 * Real.pi)))

theorem prove_claim_24 : claim_24 := by
  refine ⟨?_,random_energy_limit⟩
  rw [show 2 / Real.pi * (∫ x in (-1 : ℝ)..1, |x| * Real.sqrt (1-x^2)) = 4 / (3 * Real.pi)
    from prove_claim_23]
  exact random_energy_limit.congr' (Eventually.of_forall fun z => by unfold n32; ring)

noncomputable def graphFrac (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / Fintype.card (SimpleGraph (Fin n))

theorem graph_miss (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    miss (fun w : Toss n => P (graphOf w)) = 1 - graphFrac n P := by
  have h1 : graphFrac n P = 𝔼 G, (if P G then (1 : ℝ) else 0) := by
    rw [expect_eq_sum_div_card, sum_boole, card_univ]
    rfl
  rw [h1, ← avg_reindex (graphEquiv n)]
  have h2 : (𝔼 _ : Toss n, (1 : ℝ)) = 1 := expect_const univ_nonempty _
  calc
    _ = (𝔼 _ : Toss n, (1 : ℝ)) - 𝔼 w : Toss n, (if P (graphEquiv n w) then 1 else 0) := by
      rw [← expect_sub_distrib]
      apply expect_congr rfl
      intro w _
      change (if P (graphOf w) then (0 : ℝ) else 1) = 1 - (if P (graphOf w) then 1 else 0)
      split <;> norm_num
    _ = _ := by rw [h2]

theorem fraction_iff (P : ∀ n, SimpleGraph (Fin n) → Prop) :
    (∀ᶠ z in typical, P z.1 (graphOf z.2)) ↔
    Tendsto (fun n => graphFrac n (P n)) atTop (𝓝 1) := by
  have eq (n : ℕ) : dist (graphFrac n (P n)) 1 =
      miss (fun w : Toss n => P n (graphOf w)) := by
    rw [Real.dist_eq, abs_sub_comm, ← graph_miss]
    exact abs_of_nonneg (expect_nonneg fun _ _ => by split <;> norm_num)
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    have he : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
        miss (fun w : Toss n => P n (graphOf w)) ≤ δ := h
    filter_upwards [he (ε/2) (half_pos hε)] with n hn
    rw [eq]; exact hn.trans_lt (half_lt_self hε)
  · intro h
    apply typical_intro
    intro δ hδ
    filter_upwards [h δ hδ] with n hn
    rw [eq] at hn
    exact hn.le

def claim_25 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => graphFrac n (fun G => 0 < n ∧
      |energy (adjacency G) / n32 n - 4 / (3 * Real.pi)| < ε)) atTop (𝓝 1)

theorem prove_claim_25 : claim_25 := by
  intro ε hε
  apply (fraction_iff _).mp
  filter_upwards [size_positive, Metric.tendsto_nhds.mp random_energy_limit ε hε] with z hn h
  rw [Real.dist_eq] at h
  exact ⟨hn,h⟩

def claim_26 : Prop :=
  Tendsto (fun n => graphFrac n (fun G =>
    let A := adjacency G
    let L := sv A 0 + (trSq A - sv A 0 ^ 2) / sv A 1
    0 < sv A 1 ∧ L ≤ energy A ∧ energy A ≤ 2*L)) atTop (𝓝 1)

theorem prove_claim_26 : claim_26 := by
  have hc : 4 / (3 * Real.pi) < (9/20 : ℝ) := by
    rw [div_lt_iff₀ (by positivity : 0 < 3 * Real.pi)]
    linarith [Real.pi_gt_three]
  apply (fraction_iff _).mp
  filter_upwards [size_positive, random_energy_limit.eventually (gt_mem_nhds hc),
    random_chain (1/40) (by norm_num)] with z hn h hlow
  change energy (adjT z.2) / n32 z.1 < 9/20 at h
  rw [div_lt_iff₀ (n32pos hn)] at h
  refine ⟨hlow.1,hlow.2.1,?_⟩
  change energy (adjT z.2) ≤ 2 * lowM z.2
  linarith [hlow.2.2.2.trans hlow.2.2.1]

noncomputable def rootSum (P : ℝ[X]) : ℝ := (P.roots.map Real.sqrt).sum

theorem rootSum_mul {P Q : ℝ[X]} (hp : P ≠ 0) (hq : Q ≠ 0) :
    rootSum (P * Q) = rootSum P + rootSum Q := by
  simp [rootSum, roots_mul (mul_ne_zero hp hq)]

theorem rootSum_pow (k : ℕ) : rootSum (X ^ k) = 0 := by
  simp [rootSum, Multiset.map_nsmul, Multiset.sum_nsmul]

theorem rootSum_rect (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    rootSum (A*B).charpoly = rootSum (B*A).charpoly := by
  have h := congrArg rootSum (Matrix.charpoly_mul_comm' A B)
  rw [rootSum_mul (pow_ne_zero _ X_ne_zero) (Matrix.charpoly_monic _).ne_zero,
      rootSum_mul (pow_ne_zero _ X_ne_zero) (Matrix.charpoly_monic _).ne_zero,
      rootSum_pow, rootSum_pow, zero_add, zero_add] at h
  exact h

theorem energy_roots (A : Matrix (Fin m) (Fin n) ℝ) :
    energy A = rootSum (A * Aᴴ).charpoly := by
  rw [rootSum, sv_char, Multiset.map_map, energy, ← Fin.sum_univ_eq_sum_range,
    Finset.sum_eq_multiset_sum]
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id, Real.sqrt_sq (sv_nonneg _ _)]

theorem energy_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    energy Aᵀ = energy A := by
  rw [energy_roots, energy_roots, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose, conjTranspose_eq_transpose_of_trivial, rootSum_rect]

noncomputable def bipAdj (A : Matrix (Fin m) (Fin n) ℝ)
    (e : (Fin m ⊕ Fin n) ≃ Fin (m+n)) : Matrix (Fin (m+n)) (Fin (m+n)) ℝ :=
  reindex e e (fromBlocks 0 A Aᴴ 0)

theorem reindex_gram {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (B : Matrix α α ℝ) :
    ((reindex e e B) * (reindex e e B)ᴴ).charpoly = (B * Bᴴ).charpoly := by
  rw [← Matrix.charpoly_reindex e (B*Bᴴ)]
  congr 1
  ext i j
  simp only [reindex_apply, submatrix_apply, Matrix.mul_apply, conjTranspose_apply]
  exact Equiv.sum_comp e.symm
    (fun k => B (e.symm i) k * star (B (e.symm j) k))

theorem energy_bip (A : Matrix (Fin m) (Fin n) ℝ)
    (e : (Fin m ⊕ Fin n) ≃ Fin (m+n)) : energy (bipAdj A e) = 2 * energy A := by
  rw [energy_roots, bipAdj, reindex_gram, fromBlocks_conjTranspose,
    fromBlocks_multiply, conjTranspose_conjTranspose, conjTranspose_zero, conjTranspose_zero,
    Matrix.zero_mul, zero_add, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero,
    charpoly_fromBlocks_zero₁₂, rootSum_mul (Matrix.charpoly_monic _).ne_zero
      (Matrix.charpoly_monic _).ne_zero, rootSum_rect Aᴴ A, ← energy_roots, two_mul]

noncomputable def side (m n : ℕ) : ℝ := ((m : ℝ) + n)/2

noncomputable def splitPoint (m n : ℕ) (s : ℝ) : ℝ :=
  max (Real.sqrt (s / m)) (s / Real.sqrt (m * (n : ℝ)))

noncomputable def kmBip (u s : ℝ) : ℝ :=
  2 * (s / u + Real.sqrt ((u-1) * (s - (s / u)^2)))

theorem envelope_real {t s x y : ℝ} (ht : 1 ≤ t) (hx : 0 ≤ x)
    (h : s ≤ t * x ^ 2) (hxy : x ≤ y) (hy : y ^ 2 ≤ s) :
    y + Real.sqrt ((t-1) * (s - y ^ 2)) ≤ x + Real.sqrt ((t-1) * (s - x ^ 2)) := by
  let d := t-1
  have hd : 0 ≤ d := sub_nonneg.mpr ht
  let u := Real.sqrt (d*(s-x^2))
  let v := Real.sqrt (d*(s-y^2))
  have h' : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy _
  have hu : u ^ 2 = d*(s-x^2) :=
    Real.sq_sqrt (mul_nonneg hd (sub_nonneg.mpr (h'.trans hy)))
  have hv : v ^ 2 = d*(s-y^2) := Real.sq_sqrt (mul_nonneg hd (sub_nonneg.mpr hy))
  have bnd {a : ℝ} (ha : 0 ≤ a) (hb : s ≤ t * a ^ 2) :
      Real.sqrt (d*(s-a^2)) ≤ d*a := by
    rw [Real.sqrt_le_iff,mul_pow,sq d,mul_assoc]
    exact ⟨mul_nonneg hd ha, mul_le_mul_of_nonneg_left (by unfold d; linarith) hd⟩
  have hp : u+v ≤ d*(x+y) := by
    rw [mul_add]
    exact add_le_add (bnd hx h) (bnd (hx.trans hxy) (h.trans (mul_le_mul_of_nonneg_left h' (by linarith))))
  change y + v ≤ x + u
  rcases eq_or_lt_of_le hxy with hxy|hxy
  · subst y; exact le_rfl
  have hd' : 0 < d := lt_of_le_of_ne hd (by
    intro he; change 0 = t-1 at he; rw [show t = 1 by linarith, one_mul] at h; nlinarith)
  have hu' : 0 < u := Real.sqrt_pos_of_pos (mul_pos hd' (by nlinarith))
  have huv : 0 < u+v := add_pos_of_pos_of_nonneg hu' (Real.sqrt_nonneg _)
  apply (mul_le_mul_iff_left₀ huv).mp
  nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hxy.le)]

theorem size_amgm (m n : ℕ) : Real.sqrt (m * (n : ℝ)) ≤ side m n := by
  unfold side
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_nonneg ((m : ℝ)-n)]⟩

theorem top_average (A : Matrix (Fin m) (Fin n) 𝕜) (hm : 0 < m) :
    Real.sqrt (trSq A / m) ≤ sv A 0 := by
  rw [Real.sqrt_le_iff,div_le_iff₀ (by positivity),← sv_sq_sum]
  refine ⟨sv_nonneg A 0,?_⟩
  calc
    _ ≤ ∑ _ ∈ range m, sv A 0 ^ 2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (sv_nonneg _ _) (sv_antitone A (Nat.zero_le i)) _
    _ = _ := by simp [mul_comm]

theorem bip_rel {A : Matrix (Fin m) (Fin n) ℝ} (hm : 0 < m) (hmn : m ≤ n)
    (h : NonnegMat A) (he : trSq A = mass A) (hd : side m n ≤ mass A) :
    energy A ≤ envelope m (mass A) (splitPoint m n (mass A)) ∧
    2 * envelope m (mass A) (splitPoint m n (mass A)) ≤ kmBip (side m n) (mass A) := by
  let s := mass A
  let t := side m n
  let y := splitPoint m n s
  let x := s/t
  have hn := hm.trans_le hmn
  have hp : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmt : (m : ℝ) ≤ t := by unfold t side; linarith [show (m : ℝ) ≤ n by exact_mod_cast hmn]
  have ht := hp.trans hmt
  have ht0 : 0 < t := by linarith
  have hs : 0 ≤ s := nonneg_mass A
  have hds : t ≤ s := hd
  have hy : y ≤ sv A 0 := by
    have h1 := top_average A hm
    rw [he] at h1
    exact max_le h1 (top_lb h hm hn)
  have hlow : Real.sqrt (trSq A / m) ≤ y := by rw [he]; exact le_max_left _ _
  have hu : y ^ 2 ≤ s := (pow_le_pow_left₀ ((Real.sqrt_nonneg _).trans hlow) hy 2).trans
    ((top_le_trace hm A).trans_eq he)
  have hx : x ≤ y := le_trans (div_le_div_of_nonneg_left hs (by positivity)
    (size_amgm m n)) (le_max_right _ _)
  have hh : s ≤ t * x ^ 2 := by
    unfold x
    field_simp
    rw [sq]; exact mul_le_mul_of_nonneg_left hds hs
  constructor
  · have r := refined_upper A hm hlow hy
    rwa [he] at r
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    refine le_trans ?_ (envelope_real ht (div_nonneg hs ht0.le) hh hx hu)
    exact add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (sub_le_sub hmt le_rfl) (sub_nonneg.mpr hu)))

theorem abs_bip (hmn : m ≤ n) :
    2 * absBound m n 1 ≤ side m n * (1 + Real.sqrt (side m n)) ∧
    (m < n → 2 * absBound m n 1 < side m n * (1 + Real.sqrt (side m n))) := by
  have h1 : (m : ℝ) ≤ side m n := by
    unfold side; linarith [show (m : ℝ) ≤ n by exact_mod_cast hmn]
  rw [cap_eq]
  have eq : (2 : ℝ) * ((1 + Real.sqrt m) * (1 * Real.sqrt (m * (n : ℝ))) / 2) =
      Real.sqrt (m * (n : ℝ)) * (1 + Real.sqrt m) := by ring
  rw [eq]
  have h2 := Real.sqrt_le_sqrt h1
  constructor
  · exact mul_le_mul (size_amgm _ _) (by linarith) (by positivity)
      ((Nat.cast_nonneg _).trans h1)
  · intro h
    have he : (m : ℝ) < n := by exact_mod_cast h
    have h3 : Real.sqrt (m * (n : ℝ)) < side m n := by
      apply Real.sqrt_lt' (by unfold side; linarith [Nat.cast_nonneg (α := ℝ) m]) |>.mpr
      unfold side
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr he.ne)]
    exact mul_lt_mul_of_pos_of_nonneg' h3 (by linarith) (by positivity)
      ((Nat.cast_nonneg _).trans h1)

theorem derived_bip_comparison :
  ∀ m n : ℕ, 0 < m → m ≤ n → 2 < m+n →
    ∀ A : Matrix (Fin m) (Fin n) ℝ, (∀ i j, A i j = 0 ∨ A i j = 1) →
    ∀ e : (Fin m ⊕ Fin n) ≃ Fin (m+n),
    let s := mass A
    let Y := 2 * envelope m s (splitPoint m n s)
    energy (bipAdj A e) = 2 * energy A ∧
    (side m n ≤ s → energy (bipAdj A e) ≤ Y ∧ Y ≤ kmBip (side m n) s) ∧
    energy (bipAdj A e) ≤ 2 * absBound m n 1 ∧
    2 * absBound m n 1 ≤ side m n * (1 + Real.sqrt (side m n)) ∧
    (m < n → 2 * absBound m n 1 < side m n * (1 + Real.sqrt (side m n))) := by
  intro m n hm hmn _ A ha e
  have h : NonnegMat A := by intro i j; rcases ha i j with t|t <;> simp [t]
  have h1 : ∀ i j, A i j ≤ 1 := by intro i j; rcases ha i j with t|t <;> simp [t]
  have he : trSq A = mass A := by
    rw [trace_real, mass_eq_sum h]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
      rcases ha i j with t|t <;> simp [t]
  dsimp only
  rw [energy_bip]
  refine ⟨rfl, ?_, mul_le_mul_of_nonneg_left
    (absolute_upper hm (hm.trans_le hmn) h h1 zero_le_one) (by norm_num), abs_bip hmn⟩
  intro hd
  obtain ⟨hu,hv⟩ := bip_rel hm hmn h he hd
  exact ⟨mul_le_mul_of_nonneg_left hu (by norm_num), hv⟩

theorem reg_rows {G : SimpleGraph (Fin n)} {d : ℕ} (hd : G.IsRegularOfDegree d)
    (i : Fin n) : ∑ j, adjacency G i j = (d : ℝ) := by
  simpa [adjacency, Matrix.mulVec, dotProduct, hd.degree_eq] using
    (SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (a := (1 : ℝ)) (v := i))

theorem reg_cols {G : SimpleGraph (Fin n)} {d : ℕ} (hd : G.IsRegularOfDegree d)
    (j : Fin n) : ∑ i, adjacency G i j = (d : ℝ) := by
  rw [← reg_rows hd j]
  apply sum_congr rfl
  intro i _
  exact congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A j i) (G.isSymm_adjMatrix (α := ℝ))

theorem reg_mass {G : SimpleGraph (Fin n)} {d : ℕ} (hd : G.IsRegularOfDegree d) :
    mass (adjacency G) = (n : ℝ) * d := by
  rw [mass_eq_sum (adj_nonneg G)]
  simp [reg_cols hd]

theorem regular_eu {G : SimpleGraph (Fin n)} {d : ℕ} (hd : G.IsRegularOfDegree d)
    (x : Fin n → ℝ) : eu (adjacency G *ᵥ x) ≤ d * eu x := by
  apply le_of_sq_le_sq _ (mul_nonneg (Nat.cast_nonneg _) (eu_nn x))
  rw [mul_pow,eu_sq,eu_sq]
  let y := fun i => x i ^ 2
  have haux : ∑ i, (adjacency G *ᵥ y) i = (d : ℝ) * (x ⬝ᵥ x) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← sum_mul, reg_cols hd]
    simp [y, sq, Finset.mul_sum]
  rw [sq (d : ℝ), mul_assoc, ← haux, Finset.mul_sum]
  simp only [dotProduct]
  apply sum_le_sum
  intro i _
  have h := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset i) (f := x)
  rw [G.card_neighborFinset_eq_degree, hd.degree_eq, sq] at h
  unfold adjacency
  rw [SimpleGraph.adjMatrix_mulVec_apply, SimpleGraph.adjMatrix_mulVec_apply]
  exact h

theorem reg_top {G : SimpleGraph (Fin n)} {d : ℕ} (hd : G.IsRegularOfDegree d)
    (hn : 0 < n) : sv (adjacency G) 0 = d := by
  let i : Fin n := ⟨0,hn⟩
  have hh : (adjacency G).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact G.isSymm_adjMatrix
  have h := regular_eu hd (gVec (adjacency G) i)
  rw [gVec_norm, mul_one, sv_action hh] at h
  refine le_antisymm h ?_
  have l := top_lb (adj_nonneg G) hn hn
  rw [reg_mass hd, ← sq, Real.sqrt_sq (by positivity), mul_div_cancel_left₀ _ (by positivity)] at l
  exact l

theorem reg_lower {G : SimpleGraph (Fin n)} {d : ℕ} (hd : G.IsRegularOfDegree d)
    (hd0 : 0 < d) (hn : d < n) {L : ℝ} (hs : sv (adjacency G) 1 ≤ L) :
    (d : ℝ) + (n * d - (d : ℝ)^2) / L ≤ energy (adjacency G) := by
  have hpos : 0 < (n : ℝ) * d - (d : ℝ)^2 := by
    have e : (d : ℝ) < n := by exact_mod_cast hn
    nlinarith [mul_lt_mul_of_pos_left e (show (0 : ℝ) < d by positivity)]
  have hn0 := hd0.trans hn
  have ht := tail_le hn0 (adjacency G)
  rw [adj_trace, reg_mass hd, reg_top hd hn0] at ht
  have h2 : 0 < sv (adjacency G) 1 := by
    apply lt_of_le_of_ne (sv_nonneg _ _)
    intro e
    rw [← e, zero_mul] at ht
    exact hpos.not_ge ht
  have h := lower_bound hn0 (adjacency G) h2.ne'
  rw [adj_trace, reg_mass hd, reg_top hd hn0] at h
  exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left hpos.le h2 hs)) h

noncomputable def regFrac (n d : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  let s := univ.filter (fun G : SimpleGraph (Fin n) => G.IsRegularOfDegree d)
  ((s.filter P).card : ℝ) / s.card

theorem derived_friedman_implication :
  ∀ d : ℕ, 2 < d → ∀ ε : ℝ, 0 < ε →
    let L := 2 * Real.sqrt ((d : ℝ) - 1) + ε
    ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
    (∀ k, ∃ G : SimpleGraph (Fin (N k)), G.IsRegularOfDegree d) →
    Tendsto (fun k => regFrac (N k) d (fun G => sv (adjacency G) 1 ≤ L)) atTop (𝓝 1) →
    Tendsto (fun k => regFrac (N k) d (fun G =>
      (d : ℝ) + ((N k : ℝ) * d - (d : ℝ)^2) / L ≤ energy (adjacency G))) atTop (𝓝 1) := by
  intro d hd ε _ L N hN hne h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [hN.eventually (eventually_gt_atTop d)] with k hk
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro G hG
    obtain ⟨hr,hs⟩ := mem_filter.mp hG
    exact mem_filter.mpr ⟨hr,reg_lower (mem_filter.mp hr).2 (by omega) hk hs⟩
  · apply Eventually.of_forall
    intro k
    unfold regFrac
    dsimp
    obtain ⟨G,hG⟩ := hne k
    have hp : 0 < (univ.filter (fun K : SimpleGraph (Fin (N k)) => K.IsRegularOfDegree d)).card :=
      card_pos.mpr ⟨G,mem_filter.mpr ⟨mem_univ _,hG⟩⟩
    exact (div_le_iff₀ (by exact_mod_cast hp)).mpr (by
      rw [one_mul]
      exact Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

def palSeed (i j : Fin 12) : ℤ :=
  if i.val = 0 ∨ j.val = 0 then 1 else
    let r := (j.val + 11 - i.val) % 11
    if r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9 then 1 else -1

theorem pal_seed_entry (i j : Fin 12) : palSeed i j = 1 ∨ palSeed i j = -1 := by
  unfold palSeed
  split
  · exact Or.inl rfl
  dsimp
  split <;> simp

theorem pal_seed_dot : ∀ i j : Fin 12,
    ∑ k : Fin 12, palSeed i k * palSeed j k = if i = j then (12 : ℤ) else 0 := by
  decide

def HSize (q : ℕ) : Prop :=
  ∃ H : Matrix (Fin q) (Fin q) ℝ, H.IsHadamard

theorem Hsize_seed {q : ℕ} (hq : 0 < q) (H : Fin q → Fin q → ℤ)
    (hu : ∀ i j, H i j = 1 ∨ H i j = -1)
    (he : ∀ i j, ∑ k : Fin q, H i k * H j k = if i = j then (q : ℤ) else 0) :
    HSize q := by
  let M : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j => (H i j : ℝ)
  refine ⟨M, Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_
    (IsRegular.of_ne_zero (by rw [Fintype.card_fin]; positivity))⟩
  · intro i j
    rw [Unitary.mem_iff_star_mul_self, star_trivial]
    rcases hu i j with h|h <;> simp [M,h]
  · ext i j
    simp [M, Matrix.mul_apply, Matrix.one_apply, Function.swap]
    exact_mod_cast he i j

theorem HSize.twelve : HSize 12 := Hsize_seed (by decide) palSeed pal_seed_entry pal_seed_dot

theorem HSize.two : HSize 2 := Hsize_seed (by decide)
  (fun i j => if i.val = 1 ∧ j.val = 1 then -1 else 1) (by decide) (by decide)

theorem HSize.one : HSize 1 := Hsize_seed (by decide)
  (fun _ _ => 1) (by decide) (by decide)

theorem HSize.mul (hm : HSize m) (hn : HSize n) : HSize (m*n) := by
  obtain ⟨M,hM⟩ := hm
  obtain ⟨N,hN⟩ := hn
  exact ⟨_, (hM.kronecker hN).reindex finProdFinEquiv finProdFinEquiv⟩

def SSize (q : ℕ) : Prop :=
  ∃ H : Matrix (Fin q) (Fin q) ℝ, H.IsHadamard ∧ H.IsHermitian ∧ ∀ i, H i i = 1

theorem had_sign {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHadamard) (i j : Fin n) :
    H i j = 1 ∨ H i j = -1 := by
  have h := Unitary.mem_iff_star_mul_self.mp (hH.apply_mem i j)
  rw [star_trivial, ← sq] at h
  exact sq_eq_one_iff.mp h

theorem HSize.create_symm (h : HSize n) : SSize (n*n) := by
  obtain ⟨H,hH⟩ := h
  let e := finProdFinEquiv (m := n) (n := n)
  let f := (Equiv.prodComm (Fin n) (Fin n)).trans e
  let M := Matrix.kroneckerMap (fun x y : ℝ => x*y) H Hᵀ
  let W := reindex e f M
  have val (a b : Fin n × Fin n) : W (e a) (e b) = H a.1 b.2 * H b.1 a.2 := by
    simp [W,f,M, reindex_apply,Matrix.kroneckerMap_apply]
  refine ⟨W, (hH.kronecker hH.transpose).reindex e f, ?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    rw [star_trivial, val, val, mul_comm]
  · intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    rw [val, ← sq]
    exact sq_eq_one_iff.mpr (had_sign hH _ _)

theorem SSize.mul (hm : SSize m) (hn : SSize n) : SSize (m*n) := by
  obtain ⟨M,hM,h1,d1⟩ := hm
  obtain ⟨N,hN,h2,d2⟩ := hn
  let e := finProdFinEquiv (m := m) (n := n)
  let W := reindex e e (Matrix.kroneckerMap (fun x y : ℝ => x*y) M N)
  have val (a b : Fin m × Fin n) : W (e a) (e b) = M a.1 b.1 * N a.2 b.2 := by
    simp [W, reindex_apply,Matrix.kroneckerMap_apply]
  refine ⟨W, (hM.kronecker hN).reindex e e, ?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    rw [val, val, star_mul, h1.apply,h2.apply,mul_comm]
  · intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    rw [val,d1,d2,one_mul]

theorem SSize.pow (hs : SSize n) (k : ℕ) : SSize (n^k) := by
  induction k with
  | zero => rw [pow_zero]; exact HSize.one.create_symm
  | succ k ih => rw [pow_succ]; exact ih.mul hs

theorem size4 : SSize 4 := HSize.two.create_symm
theorem size144 : SSize 144 := HSize.twelve.create_symm

theorem energy_hadamard {H : Matrix (Fin n) (Fin n) ℝ} (h : H.IsHadamard) :
    energy H = n32 n := by
  have e : H * Hᴴ = diagonal (fun _ : Fin n => (n : ℝ)) := by
    rw [h.mul_conjTranspose,Fintype.card_fin]
    ext i j
    simp [Matrix.one_apply,diagonal_apply]
  rw [energy_roots, e, rootSum, charpoly_diagonal, Polynomial.roots_prod]
  · simp only [roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
      ← Finset.sum_eq_multiset_sum]
    simp [n32]
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

theorem adj_realize {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian)
    (hz : ∀ i, A i i = 0) (hu : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ∃ G : SimpleGraph (Fin n), adjacency G = A := by
  have hs (i j : Fin n) : A j i = A i j := by simpa using h.apply i j
  let G : SimpleGraph (Fin n) :=
    ⟨fun i j => A i j = 1, ⟨by intro i j he; rw [hs i j,he]⟩, ⟨by intro i; simp [hz]⟩⟩
  refine ⟨G,?_⟩
  ext i j
  rw [adj_entry]
  rcases hu i j with t|t <;> simp [G,t]

theorem energy_shift {A H : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian)
    (hh : H.IsHermitian) (he : (2 : ℝ) • A = onesM n - H) :
    energy H ≤ n + 2 * energy A := by
  let U : Matrix (Fin n) (Fin n) ℝ := hh.eigenvectorUnitary
  have hu : U * Uᵀ = 1 := by rw [← star_real]; exact hh.eigenvectorUnitary.property.2
  have htr : ∑ i, (Uᵀ * onesM n * U) i i = (n : ℝ) := by
    rw [trace_change _ _ hu]
    simp [Matrix.trace,onesM]
  have eq : Uᵀ * H * U = Uᵀ * onesM n * U - (2 : ℝ) • (Uᵀ * A * U) := by
    have hid : H = onesM n - (2 : ℝ) • A := by rw [he,sub_sub_cancel]
    conv_lhs => rw [hid,Matrix.mul_sub,Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul]
  rw [← diag_own hh]
  change ∑ i, |(Uᵀ * H * U) i i| ≤ _
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (diag_test ha U hu) (by norm_num : (0:ℝ) ≤ 2)))
  rw [← htr, Finset.mul_sum, ← sum_add_distrib, eq]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_sub _ _).trans_eq ?_
  rw [abs_mul, abs_of_nonneg (by rw [diag_onesM]; positivity :
    0 ≤ (Uᵀ * onesM n * U) i i), abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem graph_at_size (h : SSize n) :
    ∃ G : SimpleGraph (Fin n), n32 n ≤ n + 2 * energy (adjacency G) := by
  obtain ⟨H,hH,hS,hD⟩ := h
  let A : Matrix (Fin n) (Fin n) ℝ := (1/2 : ℝ) • (onesM n - H)
  have hs : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    have e : H j i = H i j := by simpa using hS.apply i j
    simp [A, onesM,e]
  have hu (i j : Fin n) : A i j = 0 ∨ A i j = 1 := by
    rcases had_sign hH i j with t|t <;> norm_num [A,onesM,t]
  have hz (i : Fin n) : A i i = 0 := by simp [A,onesM,hD]
  obtain ⟨G,hG⟩ := adj_realize hs hz hu
  refine ⟨G, ?_⟩
  rw [hG, ← energy_hadamard hH]
  exact energy_shift hs hS (by unfold A; rw [smul_smul]; norm_num)

theorem graph_pad {m n : ℕ} (h : m ≤ n) (G : SimpleGraph (Fin m)) :
    ∃ K : SimpleGraph (Fin n), energy (adjacency K) = energy (adjacency G) := by
  let e : (Fin m ⊕ Fin (n-m)) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le h])
  let B : Matrix (Fin m ⊕ Fin (n-m)) (Fin m ⊕ Fin (n-m)) ℝ :=
    fromBlocks (adjacency G) 0 0 0
  let A := reindex e e B
  have hh : (adjacency G).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact G.isSymm_adjMatrix
  have ha : A.IsHermitian := by
    unfold Matrix.IsHermitian A B
    rw [conjTranspose_reindex, fromBlocks_conjTranspose, hh.eq]
    simp
  have hz (i : Fin n) : A i i = 0 := by
    obtain ⟨a,rfl⟩ := e.surjective i
    cases a <;> simp [A,B,reindex_apply,adj_entry]
  have hu (i j : Fin n) : A i j = 0 ∨ A i j = 1 := by
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    cases a <;> cases b <;> simp [A,B,reindex_apply,adj_mem]
  obtain ⟨K,hK⟩ := adj_realize ha hz hu
  refine ⟨K, ?_⟩
  rw [hK, energy_roots]
  unfold A B
  rw [reindex_gram, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mul,add_zero,
    charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero]
  rw [rootSum_mul (Matrix.charpoly_monic _).ne_zero (pow_ne_zero _ X_ne_zero),rootSum_pow,add_zero]
  exact (energy_roots _).symm

theorem diff_powers {i j : ℕ} (h : i < j) (a b : ℕ) :
    (144 : ℕ)^i * 4^b ≠ 144^j * 4^a := by
  intro he
  have he' : (4 : ℕ)^b = 144^(j-i)*4^a := by
    apply Nat.mul_left_cancel (show 0 < (144 : ℕ)^i by positivity)
    rwa [← mul_assoc, ← pow_add, Nat.add_sub_of_le h.le]
  have hd : (3 : ℕ) ∣ 4^b := by
    rw [he']
    exact dvd_mul_of_dvd_left (dvd_trans (by decide : (3 : ℕ) ∣ 144)
      (dvd_pow_self _ (by omega : j-i ≠ 0))) _
  exact (by decide : ¬ (3 : ℕ) ∣ 4) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)

theorem near_sizes (δ : ℝ) (hδ : 0 < δ) :
    ∃ a b : ℕ, SSize a ∧ SSize b ∧ 0 < a ∧ a < b ∧ (b : ℝ) < (1+δ)*a := by
  have hpow (i : ℕ) : ∃ r : ℕ, (4 : ℝ)^r ≤ 144^i ∧ (144 : ℝ)^i < 4^(r+1) :=
    exists_nat_pow_near (one_le_pow₀ (by norm_num)) (by norm_num)
  choose r hr using hpow
  let f := fun i : ℕ => (144 : ℝ)^i / 4^(r i)
  have hf (i : ℕ) : f i ∈ Set.Icc (1 : ℝ) 4 := by
    refine ⟨(one_le_div (by positivity)).mpr (hr i).1, ?_⟩
    apply le_of_lt
    unfold f
    rw [div_lt_iff₀ (by positivity)]
    simpa [pow_succ, mul_comm] using (hr i).2
  obtain ⟨x,_,u,hu,ht⟩ := isCompact_Icc.tendsto_subseq hf
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq δ hδ
  let i := u N
  let j := u (N+1)
  have hij : i < j := hu (Nat.lt_succ_self _)
  have he : |f i - f j| < δ := by
    simpa only [Real.dist_eq,Function.comp_apply] using hN N le_rfl (N+1) (Nat.le_succ _)
  let a := (144 : ℕ)^i * 4^(r j)
  let b := (144 : ℕ)^j * 4^(r i)
  have hna : SSize a := (size144.pow i).mul (size4.pow _)
  have hnb : SSize b := (size144.pow j).mul (size4.pow _)
  have ab : a ≠ b := diff_powers hij _ _
  have hab : f i < (1+δ)*f j := by
    nlinarith [(abs_lt.mp he).2,(hf j).1]
  have hba : f j < (1+δ)*f i := by
    nlinarith [(abs_lt.mp he).1,(hf i).1]
  rcases lt_or_gt_of_ne ab with h|h
  · refine ⟨a,b,hna,hnb,by unfold a; positivity,h,?_⟩
    unfold f at hba
    unfold a b
    push_cast
    field_simp at hba
    linarith
  · refine ⟨b,a,hnb,hna,by unfold b; positivity,h,?_⟩
    unfold f at hab
    unfold a b
    push_cast
    field_simp at hab
    linarith

theorem dense_sizes (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, SSize k ∧ k ≤ n ∧ (n : ℝ) < (1+δ) * k := by
  obtain ⟨a,b,ha,hb,hpa,hab,he⟩ := near_sizes δ hδ
  have hpa' : (0 : ℝ) < a := by positivity
  have hpb' : (0 : ℝ) < b := by exact_mod_cast hpa.trans hab
  have hx : 1 < (b : ℝ)/a := (one_lt_div hpa').mpr (by exact_mod_cast hab)
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (4 : ℝ) hx
  filter_upwards [eventually_ge_atTop (a^K)] with n hn
  have hn' : (a : ℝ)^K ≤ n := by exact_mod_cast hn
  obtain ⟨u,hu,hu'⟩ := exists_nat_pow_near ((one_le_div (by positivity : 0 < (a : ℝ)^K)).mpr hn')
    (by norm_num : (1 : ℝ) < 4)
  rw [le_div_iff₀ (by positivity)] at hu
  rw [div_lt_iff₀ (by positivity), pow_succ] at hu'
  let s := (4 : ℝ)^u * a^K
  let r := (b : ℝ)/a
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hs).mpr hu) hx
  rw [le_div_iff₀ hs] at hj
  rw [div_lt_iff₀ hs,pow_succ] at hj'
  have hjK : j ≤ K := by
    by_contra! h
    have hx' := pow_le_pow_right₀ hx.le h.le
    have e : (n : ℝ) < 4*s := by unfold s; linarith only [hu']
    exact (not_lt_of_ge hj) (e.trans (mul_lt_mul_of_pos_right (hK.trans_le hx') hs))
  let k := 4^u * a^(K-j) * b^j
  have hk : (k : ℝ) = r^j * s := by
    unfold k r s
    push_cast
    rw [div_pow]
    field_simp
    rw [show (a : ℝ)^K = a^(K-j) * (a : ℝ)^j by
      rw [← pow_add, Nat.sub_add_cancel hjK]]
  refine ⟨k, ((size4.pow u).mul (ha.pow _)).mul (hb.pow j), ?_, ?_⟩
  · have : (k : ℝ) ≤ n := hk.trans_le hj
    exact_mod_cast this
  · rw [hk]
    have h0 : 0 < r := zero_lt_one.trans hx
    have h1 : r < 1+δ := (div_lt_iff₀ hpa').mpr he
    have h2 : (n : ℝ) < r^j * r * s := hj'
    calc
      _ < r * (r^j * s) := by nlinarith only [h2]
      _ < _ := mul_lt_mul_of_pos_right h1 (by positivity)

theorem diff_n32 {k n : ℕ} (hk : k ≤ n) :
    n32 n - n32 k ≤ 2 * ((n : ℝ) - k) * Real.sqrt n := by
  have hle : (k : ℝ) ≤ n := by exact_mod_cast hk
  have h := Real.sqrt_le_sqrt hle
  have hc : 0 ≤ Real.sqrt n ^ 2 + Real.sqrt n * Real.sqrt k - Real.sqrt k ^ 2 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith [show 0 ≤ Real.sqrt n * Real.sqrt k by positivity]
  have he := mul_nonneg (sub_nonneg.mpr h) hc
  unfold n32
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have ht := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  nlinarith only [he, congrArg (fun u => u * Real.sqrt n) hs,
    congrArg (fun u => u * Real.sqrt k) ht, congrArg (fun u => u * Real.sqrt n) ht]

def energyEventually : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ G : SimpleGraph (Fin n),
      (1-ε) * (n/2 : ℝ) * (1 + Real.sqrt n) ≤ energy (adjacency G)

theorem energyEventually_holds : energyEventually := by
  intro ε hε
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [dense_sizes (ε/4) (by positivity),ht.eventually (eventually_ge_atTop (4/ε))]
    with n h hs
  obtain ⟨k,hk,hkn,hclose⟩ := h
  have hn : (k : ℝ) ≤ n := by exact_mod_cast hkn
  obtain ⟨G,hG⟩ := graph_at_size hk
  obtain ⟨K,hK⟩ := graph_pad hkn G
  refine ⟨K, ?_⟩
  rw [hK]
  have hc : (n : ℝ) - k ≤ ε / 4 * n := by nlinarith
  have he := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg n)
  have hu := diff_n32 hkn
  unfold n32 at hu hG
  change 4/ε ≤ Real.sqrt n at hs
  rw [div_le_iff₀ hε] at hs
  linarith only [hG, hu, he, hn, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n),
    mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]

theorem tracefree_lower {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) (hn : 0 < n)
    (htr : A.trace = 0) : 2 * sv A 0 ≤ energy A := by
  have hx : sv A 0 ∈ univ.val.map (fun i : Fin n => sv A i) :=
    Multiset.mem_map.mpr ⟨⟨0,hn⟩, by simp, rfl⟩
  rw [herm_sv h] at hx
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hx
  rw [energy_herm h, ← hi, ← add_sum_erase _ _ (mem_univ i), two_mul]
  have e := h.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id, htr] at e
  rw [← add_sum_erase _ _ (mem_univ i)] at e
  have hh := abs_sum_le_sum_abs (s := univ.erase i) h.eigenvalues
  rw [show ∑ j ∈ univ.erase i, h.eigenvalues j = -h.eigenvalues i by linarith,abs_neg] at hh
  exact add_le_add le_rfl hh

theorem joint_example :
  ∃ n : ℕ, 0 < n ∧ ∃ G : SimpleGraph (Fin n),
    let m := (edgeCount G : ℝ)
    (n : ℝ) / 2 ≤ m ∧
    energy (adjacency G) = 2*m/n +
      Real.sqrt (((n : ℝ)-1)*(2*m - (2*m/n)^2)) ∧
    2*m/n + Real.sqrt (((n : ℝ)-1)*(2*m - (2*m/n)^2)) = (n/2 : ℝ)*(1+Real.sqrt n) := by
  let G : SimpleGraph (Fin 4) := ⊤
  have hmass : mass (adjacency G) = 12 := by
    norm_num [mass,adj_entry,G,Fin.sum_univ_succ]
  have he : edgeCount G = 6 := by
    have e := adj_mass G
    have : (edgeCount G : ℝ) = 6 := by linarith
    exact_mod_cast this
  have hh : (adjacency G).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp [adj_entry, G, eq_comm]
  have hl := tracefree_lower hh (by decide) (by simp [Matrix.trace,adj_entry])
  have h3 := top_lb (adj_nonneg G) (by decide) (by decide)
  rw [hmass] at h3
  have hu := (prove_claim_17 4 (by decide) G 6 he (by norm_num)).1
  have e4 : Real.sqrt 4 = 2 := by norm_num
  have e9 : Real.sqrt 9 = 3 := by norm_num
  refine ⟨4,by decide,G,?_⟩
  have e16 : Real.sqrt 16 = 4 := by norm_num
  norm_num [he,e4,e9,e16] at hu hl h3 ⊢
  exact le_antisymm hu (by linarith)

noncomputable def kmMiddle (n m : ℕ) : ℝ :=
  2 * (m:ℝ) / n + Real.sqrt (((n:ℝ)-1) * (2*(m:ℝ)-(2*(m:ℝ)/n)^2))

noncomputable def kmUpper (n : ℕ) : ℝ := (n/2:ℝ) * (1+Real.sqrt n)

theorem sharp_tail (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (n:ℝ)/2 ≤ edgeCount G ∧
      (1-ε) * kmUpper n ≤ energy (adjacency G) ∧
      energy (adjacency G) ≤ kmMiddle n (edgeCount G) ∧
      kmMiddle n (edgeCount G) ≤ kmUpper n := by
  let δ := min ε (1/2:ℝ)
  have hp : 0 < δ := lt_min hε (by norm_num)
  filter_upwards [energyEventually_holds δ hp, eventually_ge_atTop 9] with n hn h9
  obtain ⟨G,hG⟩ := hn
  have hδ : δ ≤ 1/2 := min_le_right ..
  have hε' : δ ≤ ε := min_le_left ..
  have hr : (9:ℝ) ≤ n := by exact_mod_cast h9
  have h3 : 3 ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hpδ : 0 ≤ 1-δ := by linarith
  have hne : (n:ℝ) ≤ energy (adjacency G) := by
    calc
      _ = (1-1/2:ℝ)*(n/2:ℝ)*(1+3) := by ring
      _ ≤ (1-δ)*(n/2:ℝ)*(1+Real.sqrt n) := by gcongr
      _ ≤ _ := hG
  have hm : (n:ℝ)/2 ≤ edgeCount G := by
    have hu := general_qm (adjacency G)
    rw [adj_trace,adj_mass] at hu
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)*(2*(edgeCount G:ℝ)))
    have hineq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) (hne.trans hu) 2
    nlinarith only [hr,hineq,hsq]
  refine ⟨G,hm,?_,prove_claim_17 n (by omega) G _ rfl hm⟩
  rw [kmUpper,← mul_assoc]
  apply le_trans _ hG
  gcongr

def sharpOnTails : Prop :=
  ∀ N : ℕ,
    IsLeast {c : ℝ | ∀ n : ℕ, 0 < n → N ≤ n → ∀ G : SimpleGraph (Fin n),
      (n:ℝ)/2 ≤ edgeCount G → energy (adjacency G) ≤ c * kmMiddle n (edgeCount G)} 1 ∧
    IsLeast {c : ℝ | ∀ n : ℕ, 0 < n → N ≤ n → ∀ G : SimpleGraph (Fin n),
      (n:ℝ)/2 ≤ edgeCount G → kmMiddle n (edgeCount G) ≤ c * kmUpper n} 1

theorem sharpOnTails_holds : sharpOnTails := by
  intro N
  have test (c : ℝ) (hc : c < 1) :
      ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ G : SimpleGraph (Fin n), (n:ℝ)/2 ≤ edgeCount G ∧
        c * kmMiddle n (edgeCount G) < energy (adjacency G) ∧
        c * kmUpper n < kmMiddle n (edgeCount G) := by
    let ε := (1-max c 0)/2
    have he : 0 < ε := half_pos (sub_pos.mpr (max_lt hc (by norm_num)))
    obtain ⟨n,h,hn,hN⟩ := ((sharp_tail ε he).and
      ((eventually_gt_atTop 0).and (eventually_ge_atTop N))).exists
    obtain ⟨G,hm,hG,hl,hu⟩ := h
    have hup : 0 < kmUpper n := by unfold kmUpper; positivity
    have hε : c < 1-ε := by unfold ε; linarith [le_max_left c (0:ℝ)]
    have he' : 0 < 1-ε := by unfold ε; linarith [le_max_right c (0:ℝ)]
    have hm' : 0 < kmMiddle n (edgeCount G) := (mul_pos he' hup).trans_le (hG.trans hl)
    exact ⟨n,hn,hN,G,hm,
      (mul_lt_mul_of_pos_right hε hm').trans_le ((mul_le_mul_of_nonneg_left hu he'.le).trans hG),
      (mul_lt_mul_of_pos_right hε hup).trans_le (hG.trans hl)⟩
  constructor
  · constructor
    · intro n hn _ G hm
      rw [one_mul]
      exact (prove_claim_17 n hn G _ rfl hm).1
    · intro c hc
      by_contra! h
      obtain ⟨n,hn,hN,G,hm,hg,_⟩ := test c h
      exact hg.not_ge (hc n hn hN G hm)
  · constructor
    · intro n hn _ G hm
      rw [one_mul]
      exact (prove_claim_17 n hn G _ rfl hm).2
    · intro c hc
      by_contra! h
      obtain ⟨n,hn,hN,G,hm,_,hg⟩ := test c h
      exact hg.not_ge (hc n hn hN G hm)

def highEnergyAt (ε : ℝ) (n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), (1-ε)*(n/2 : ℝ)*(1+Real.sqrt n) ≤ energy (adjacency G)

def claim_29 : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun N : ℕ => (((Icc 1 (N+1)).filter fun n => ¬ highEnergyAt ε n).card:ℝ)/((N:ℝ)+1))
    atTop (𝓝 0)

theorem prove_claim_29 : claim_29 := by
  intro ε hε
  obtain ⟨M,hm⟩ := eventually_atTop.mp (energyEventually_holds ε hε)
  have hg : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun N : ℕ => (M:ℝ)/((N:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun N => ?_) (fun N => ?_)
  · dsimp;positivity
  dsimp
  gcongr
  have hs : ((Icc 1 (N+1)).filter fun n => ¬ highEnergyAt ε n) ⊆ range M := by
    intro n hn
    exact mem_range.mpr (lt_of_not_ge fun h => (mem_filter.mp hn).2 (hm n h))
  simpa using card_le_card hs

def claim_30 : Prop :=
    IsLeast {c : ℝ | ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n),
      (n:ℝ)/2 ≤ edgeCount G → energy (adjacency G) ≤ c * kmMiddle n (edgeCount G)} 1 ∧
    IsLeast {c : ℝ | ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n),
      (n:ℝ)/2 ≤ edgeCount G → kmMiddle n (edgeCount G) ≤ c * kmUpper n} 1

theorem prove_claim_30 : claim_30 := by
  have h := sharpOnTails_holds 0
  exact ⟨⟨fun n hn => h.1.1 n hn (Nat.zero_le n),
    fun _ hc => h.1.2 (fun n hn _ => hc n hn)⟩,
    ⟨fun n hn => h.2.1 n hn (Nat.zero_le n),
    fun _ hc => h.2.2 (fun n hn _ => hc n hn)⟩⟩

end Audit.A3672
