import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3730

open scoped BigOperators Matrix

def IsPolicy {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def PolicyExp {A : Type} [Fintype A] (p : A → ℝ) (f : A → ℝ) : ℝ :=
  ∑ a, p a * f a

noncomputable def CQLPenalty {A : Type} [Fintype A] (p ν β : A → ℝ) : ℝ :=
  ∑ a, p a * ((p a - ν a) / β a)

structure MDPStruct (S A : Type) [Fintype S] [Fintype A] where
  reward : S → A → ℝ
  trans : S → A → S → ℝ
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, ∑ s', trans s a s' = 1

def IsStateDist {S : Type} [Fintype S] (d : S → ℝ) : Prop :=
  (∀ s, 0 ≤ d s) ∧ ∑ s, d s = 1

def IsPolicyFamily {S A : Type} [Fintype S] [Fintype A]
    (π : S → A → ℝ) : Prop := ∀ s, IsPolicy (π s)

def PushDist {S : Type} [Fintype S] (d : S → ℝ) (P : S → S → ℝ) : S → ℝ :=
  fun s' => ∑ s, d s * P s s'

def PolicyKernel {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) : S → S → ℝ :=
  fun s s' => ∑ a, π s a * M.trans s a s'

def PolicyReward {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) : S → ℝ :=
  fun s => ∑ a, π s a * M.reward s a

def DistIter {S : Type} [Fintype S] (d : S → ℝ) (P : S → S → ℝ) : ℕ → S → ℝ
  | 0 => d
  | n + 1 => PushDist (DistIter d P n) P

noncomputable def DiscountedOccupancy {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (d0 : S → ℝ) (γ : ℝ) : S → ℝ :=
  fun s => (1 - γ) * ∑' n : ℕ, γ ^ n * DistIter d0 (PolicyKernel M π) n s

noncomputable def DiscountedReturn {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (d0 : S → ℝ) (γ : ℝ) : ℝ :=
  ∑' n : ℕ, γ ^ n * ∑ s, DistIter d0 (PolicyKernel M π) n s * PolicyReward M π s

noncomputable def CQLStatePenalty {S A : Type} [Fintype S] [Fintype A]
    (π β : S → A → ℝ) (s : S) : ℝ := CQLPenalty (π s) (β s) (β s)

lemma one_state_return
    (r : ℝ) (γ : ℝ) (hγ : |γ| < 1) :
    DiscountedReturn
      ({ reward := fun (_ : Unit) (_ : Unit) => r
         trans := fun (_ : Unit) (_ : Unit) (_ : Unit) => 1
         trans_nonneg := by intros; norm_num
         trans_sum := by intros; simp } : MDPStruct Unit Unit)
      (fun (_ : Unit) (_ : Unit) => 1) (fun (_ : Unit) => 1) γ = r / (1 - γ) := by
  have hiter : ∀ n : ℕ,
      DistIter (fun (_ : Unit) => 1) (fun (_ : Unit) (_ : Unit) => 1) n =
        fun (_ : Unit) => 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext s'
      simp [DistIter, PushDist, ih]
  have hkernel :
      PolicyKernel
        ({ reward := fun (_ : Unit) (_ : Unit) => r
           trans := fun (_ : Unit) (_ : Unit) (_ : Unit) => 1
           trans_nonneg := by intros; norm_num
           trans_sum := by intros; simp } : MDPStruct Unit Unit)
        (fun (_ : Unit) (_ : Unit) => 1) = fun (_ : Unit) (_ : Unit) => 1 := by
    funext s s'
    simp [PolicyKernel]
  simp only [DiscountedReturn, hkernel, hiter, PolicyReward,
    Finset.univ_unique, Finset.sum_singleton, one_mul]
  have hpow : (fun n : ℕ => γ ^ n * r) = (fun n : ℕ => r * γ ^ n) := by
    funext n
    ring
  rw [hpow]
  rw [tsum_mul_left]
  have hgeom : (∑' n : ℕ, γ ^ n) = (1 - γ)⁻¹ := tsum_geometric_of_norm_lt_one hγ
  rw [hgeom]
  field_simp

lemma penalty_self {A : Type} [Fintype A] (p β : A → ℝ)
    (hp : IsPolicy p) (hβ : IsPolicy β) (hpos : ∀ a, 0 < β a) :
    CQLPenalty p β β = ∑ a, (p a - β a) ^ 2 / β a := by
  unfold CQLPenalty
  have hleft : ∀ a, p a * ((p a - β a) / β a) = p a ^ 2 / β a - p a := by
    intro a
    have hb : β a ≠ 0 := ne_of_gt (hpos a)
    field_simp [hb]
  have hright : ∀ a, (p a - β a) ^ 2 / β a =
      p a ^ 2 / β a - 2 * p a + β a := by
    intro a
    have hb : β a ≠ 0 := ne_of_gt (hpos a)
    field_simp [hb]
    ring
  simp_rw [hleft, hright]
  have htwo : (∑ a, 2 * p a) = 2 := by
    rw [← Finset.mul_sum, hp.2]
    norm_num
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hβ.2, htwo]
  norm_num
  ring

lemma penalty_mid {A : Type} [Fintype A] (ν β : A → ℝ)
    (hν : IsPolicy ν) (hβ : IsPolicy β) (hpos : ∀ a, 0 < β a) :
    CQLPenalty (fun a => (ν a + β a) / 2) ν β =
      -∑ a, (ν a - β a) ^ 2 / (4 * β a) := by
  unfold CQLPenalty
  have hpoint : ∀ a,
      ((ν a + β a) / 2) * (((ν a + β a) / 2 - ν a) / β a) =
        β a / 4 - ν a ^ 2 / (4 * β a) := by
    intro a
    have hb : β a ≠ 0 := ne_of_gt (hpos a)
    field_simp [hb]
    ring
  have hsq : ∀ a, (ν a - β a) ^ 2 / (4 * β a) =
      ν a ^ 2 / (4 * β a) - ν a / 2 + β a / 4 := by
    intro a
    have hb : β a ≠ 0 := ne_of_gt (hpos a)
    field_simp [hb]
    ring
  simp_rw [hpoint, hsq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hνhalf : (∑ a, ν a / 2) = 1 / 2 := by
    rw [← Finset.sum_div, hν.2]
  have hβquarter : (∑ a, β a / 4) = 1 / 4 := by
    rw [← Finset.sum_div, hβ.2]
  rw [hνhalf, hβquarter]
  ring

theorem necessity_behavior {A : Type} [Fintype A] [Nonempty A]
    (β ν : A → ℝ) (hβ : IsPolicy β) (hpos : ∀ a, 0 < β a)
    (hν : IsPolicy ν) :
    (∀ p : A → ℝ, IsPolicy p → 0 ≤ CQLPenalty p ν β) → ν = β := by
  intro h
  let p : A → ℝ := fun a => (ν a + β a) / 2
  have hp : IsPolicy p := by
    constructor
    · intro a
      exact div_nonneg (add_nonneg (hν.1 a) (hβ.1 a)) (by norm_num)
    · dsimp [p]
      rw [← Finset.sum_div]
      have hsum : (∑ a, (ν a + β a)) = 2 := by
        rw [Finset.sum_add_distrib, hν.2, hβ.2]
        norm_num
      rw [hsum]
      norm_num
  have hnonneg := h p hp
  rw [penalty_mid ν β hν hβ hpos] at hnonneg
  have hsum_nonneg : 0 ≤ ∑ a, (ν a - β a) ^ 2 / (4 * β a) := by
    apply Finset.sum_nonneg
    intro a ha
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (le_of_lt (hpos a)))
  have hzero : ∑ a, (ν a - β a) ^ 2 / (4 * β a) = 0 := by linarith
  have hEach : ∀ a, (ν a - β a) ^ 2 / (4 * β a) = 0 := by
    intro a
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun a ha =>
      div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (le_of_lt (hpos a))))).mp
        hzero a (Finset.mem_univ a)
  funext a
  have hsq : (ν a - β a) ^ 2 = 0 := by
    have hz := hEach a
    have hden : (4 * β a) ≠ 0 :=
      mul_ne_zero (by norm_num) (ne_of_gt (hpos a))
    exact (div_eq_zero_iff.mp hz).resolve_right hden
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

def PolicyKernelMatrix {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDPStruct S A) (π : S → A → ℝ) : Matrix S S ℝ :=
  fun s s' => ∑ a, π s a * M.trans s a s'

lemma policyKernelMatrix_rowStochastic {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDPStruct S A) (π : S → A → ℝ) (hπ : IsPolicyFamily π) :
    PolicyKernelMatrix M π ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro s s'
    exact Finset.sum_nonneg fun a _ => mul_nonneg ((hπ s).1 a) (M.trans_nonneg s a s')
  · intro s
    dsimp [PolicyKernelMatrix]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, M.trans_sum, mul_one]
    exact (hπ s).2

noncomputable def MatrixDistAt {S : Type} [Fintype S] [DecidableEq S]
    (K : Matrix S S ℝ) (d0 : S → ℝ) (n : ℕ) : S → ℝ := d0 ᵥ* K ^ n

noncomputable def MatrixDiscountedReturn {S : Type} [Fintype S] [DecidableEq S]
    (γ : ℝ) (K : Matrix S S ℝ) (d0 r : S → ℝ) : ℝ :=
  ∑' n : ℕ, γ ^ n * ∑ s, MatrixDistAt K d0 n s * r s

noncomputable def MatrixOccupancy {S : Type} [Fintype S] [DecidableEq S]
    (γ : ℝ) (K : Matrix S S ℝ) (d0 : S → ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * MatrixDistAt K d0 n s

lemma matrixDistAt_nonneg {S : Type} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
    (hK : K ∈ Matrix.rowStochastic ℝ S) {d0 : S → ℝ} (hd0 : ∀ s, 0 ≤ d0 s)
    (n : ℕ) (s : S) : 0 ≤ MatrixDistAt K d0 n s := by
  exact Matrix.nonneg_vecMul_of_mem_rowStochastic
    ((Matrix.rowStochastic ℝ S).pow_mem hK n) hd0 s

lemma matrix_sum_distAt {S : Type} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
    (hK : K ∈ Matrix.rowStochastic ℝ S) {d0 : S → ℝ}
    (hd0 : ∑ s, d0 s = 1) (n : ℕ) : ∑ s, MatrixDistAt K d0 n s = 1 := by
  induction n with
  | zero => simpa [MatrixDistAt] using hd0
  | succ n ih =>
      rw [MatrixDistAt, pow_succ, ← Matrix.vecMul_vecMul]
      change ∑ s, (d0 ᵥ* K ^ n ᵥ* K) s = 1
      rw [← dotProduct_one, ← Matrix.dotProduct_mulVec,
        Matrix.one_vecMul_of_mem_rowStochastic hK, dotProduct_one]
      exact ih

lemma matrix_distAt_le_one {S : Type} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
    (hK : K ∈ Matrix.rowStochastic ℝ S) {d0 : S → ℝ}
    (hd00 : ∀ s, 0 ≤ d0 s) (hd0_1 : ∑ s, d0 s = 1)
    (n : ℕ) (s : S) : MatrixDistAt K d0 n s ≤ 1 := by
  have h := Finset.single_le_sum
    (fun t (_ : t ∈ Finset.univ) => matrixDistAt_nonneg hK hd00 n t)
    (Finset.mem_univ s)
  simpa [matrix_sum_distAt hK hd0_1 n] using h

lemma matrix_summable_discounted_dist {S : Type} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
    (hK : K ∈ Matrix.rowStochastic ℝ S) {d0 : S → ℝ}
    (hd0_0 : ∀ s, 0 ≤ d0 s) (hd0_1 : ∑ s, d0 s = 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    Summable (fun n : ℕ => γ ^ n * MatrixDistAt K d0 n s) := by
  have hγabs : |γ| < 1 := by simpa [abs_of_nonneg hγ0] using hγ1
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg hγ0 n) (matrixDistAt_nonneg hK hd0_0 n s))
    (fun n => mul_le_of_le_one_right (pow_nonneg hγ0 n)
      (matrix_distAt_le_one hK hd0_0 hd0_1 n s))
    (summable_geometric_of_abs_lt_one hγabs)

lemma matrix_return_eq_occupancy {S : Type} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
    (hK : K ∈ Matrix.rowStochastic ℝ S) {d0 : S → ℝ}
    (hd0_0 : ∀ s, 0 ≤ d0 s) (hd0_1 : ∑ s, d0 s = 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) :
    MatrixDiscountedReturn γ K d0 r =
      (1 / (1 - γ)) * ∑ s, MatrixOccupancy γ K d0 s * r s := by
  let v : ℕ → S → ℝ := fun n s => γ ^ n * MatrixDistAt K d0 n s
  have hv (s : S) : Summable (fun n => v n s) :=
    matrix_summable_discounted_dist hK hd0_0 hd0_1 hγ0 hγ1 s
  have hvr (s : S) : Summable (fun n => v n s * r s) := (hv s).mul_right (r s)
  have hret : MatrixDiscountedReturn γ K d0 r = ∑' n : ℕ, ∑ s, v n s * r s := by
    unfold MatrixDiscountedReturn
    apply tsum_congr
    intro n
    dsimp [v]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hswap : (∑' n : ℕ, ∑ s, v n s * r s) =
      ∑ s, ∑' n : ℕ, v n s * r s := by
    exact Summable.tsum_finsetSum (fun s (_ : s ∈ Finset.univ) => hvr s)
  rw [hret, hswap]
  unfold MatrixOccupancy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  dsimp [v]
  field_simp [ne_of_gt (sub_pos.mpr hγ1)]
  simpa only [v, mul_comm] using (hv s).tsum_mul_right (r s)

lemma matrix_return_sub_const_reward {S : Type} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ}
    (hK : K ∈ Matrix.rowStochastic ℝ S) {d0 : S → ℝ}
    (hd0_0 : ∀ s, 0 ≤ d0 s) (hd0_1 : ∑ s, d0 s = 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r D : S → ℝ) (α : ℝ) :
    MatrixDiscountedReturn γ K d0 (fun s => r s - α * D s) =
      MatrixDiscountedReturn γ K d0 r -
        α * ((1 / (1 - γ)) * ∑ s, MatrixOccupancy γ K d0 s * D s) := by
  rw [matrix_return_eq_occupancy hK hd0_0 hd0_1 hγ0 hγ1,
    matrix_return_eq_occupancy hK hd0_0 hd0_1 hγ0 hγ1]
  simp only [mul_sub, Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;> ring

def Maximizes {S A : Type} [Fintype S] [Fintype A]
    (f : (S → A → ℝ) → ℝ) (p : S → A → ℝ) : Prop :=
  IsPolicyFamily p ∧ ∀ q, IsPolicyFamily q → f q ≤ f p

noncomputable def CQLValueObjective {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ) : ℝ :=
  MatrixDiscountedReturn γ (PolicyKernelMatrix M π) ρ
    (fun s => PolicyReward M π s - α * CQLStatePenalty π β s)

noncomputable def CQLPenalizedObjectiveMatrix {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ) : ℝ :=
  MatrixDiscountedReturn γ (PolicyKernelMatrix M π) ρ (PolicyReward M π) -
    α * (1 / (1 - γ)) *
      ∑ s, MatrixOccupancy γ (PolicyKernelMatrix M π) ρ s * CQLStatePenalty π β s

lemma cql_objectives_eq {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ)
    (hπ : IsPolicyFamily π) (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∑ s, ρ s = 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    CQLValueObjective M π β ρ γ α = CQLPenalizedObjectiveMatrix M π β ρ γ α := by
  unfold CQLValueObjective CQLPenalizedObjectiveMatrix
  rw [matrix_return_sub_const_reward (policyKernelMatrix_rowStochastic M π hπ)
    hρ0 hρ1 hγ0 hγ1 (PolicyReward M π) (CQLStatePenalty π β) α]
  ring

def claim_2 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [Nonempty S] [Nonempty A]
    (M : MDPStruct S A) (β πstar : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ),
    IsPolicyFamily β → (∀ s a, 0 < β s a) →
    (∀ s, 0 ≤ ρ s) → (∑ s, ρ s = 1) → 0 < γ → γ < 1 →
    (Maximizes (CQLValueObjective M · β ρ γ α) πstar ↔
      Maximizes (CQLPenalizedObjectiveMatrix M · β ρ γ α) πstar)

theorem prove_claim_2 : claim_2 := by
  unfold claim_2
  intro S A instS instA instDec instNS instNA M β πstar ρ γ α
  intro hβ hβpos hρ0 hρ1 hγ0 hγ1
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro q hq
    change CQLPenalizedObjectiveMatrix M q β ρ γ α ≤
      CQLPenalizedObjectiveMatrix M πstar β ρ γ α
    rw [← cql_objectives_eq M q β ρ γ α hq hρ0 hρ1 (le_of_lt hγ0) hγ1,
      ← cql_objectives_eq M πstar β ρ γ α h.1 hρ0 hρ1 (le_of_lt hγ0) hγ1]
    exact h.2 q hq
  · intro h
    refine ⟨h.1, ?_⟩
    intro q hq
    change CQLValueObjective M q β ρ γ α ≤
      CQLValueObjective M πstar β ρ γ α
    rw [cql_objectives_eq M q β ρ γ α hq hρ0 hρ1 (le_of_lt hγ0) hγ1,
      cql_objectives_eq M πstar β ρ γ α h.1 hρ0 hρ1 (le_of_lt hγ0) hγ1]
    exact h.2 q hq

noncomputable def Bellman {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (γ : ℝ) (q : S → A → ℝ) : S → A → ℝ :=
  fun s a => M.reward s a + γ *
    ∑ s', M.trans s a s' * PolicyExp (π s') (q s')

noncomputable def TrueIter {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (γ : ℝ) (q0 : S → A → ℝ) :
    ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => Bellman M π γ (TrueIter M π γ q0 n)

noncomputable def NuCQLIter {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π β ν : S → A → ℝ) (γ α : ℝ) (q0 : S → A → ℝ) :
    ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => fun s a => Bellman M π γ (NuCQLIter M π β ν γ α q0 n) s a -
      α * ((π s a - ν s a) / β s a)

lemma nuCQLIter_eq_true {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π β ν : S → A → ℝ) (γ α : ℝ) (q0 : S → A → ℝ)
    (hπν : ∀ s a, π s a = ν s a) (n : ℕ) :
    NuCQLIter M π β ν γ α q0 n = TrueIter M π γ q0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [NuCQLIter, TrueIter, ih, hπν, sub_self, zero_div, mul_zero, sub_zero]

def claim_4 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : MDPStruct S A) (π β ν : S → A → ℝ) (q0 : S → A → ℝ)
    (γ α : ℝ) (k : ℕ),
    IsPolicyFamily π → IsPolicyFamily β → (∀ s a, 0 < β s a) →
    IsPolicyFamily ν → 0 < γ → γ < 1 → 0 < α → 0 < k →
    (∀ s, PolicyExp (π s) (NuCQLIter M π β ν γ α q0 (k + 1) s) ≤
      PolicyExp (π s) (TrueIter M π γ q0 (k + 1) s)) →
    ν = β

def zeroMDP : MDPStruct Unit Bool where
  reward := fun _ _ => 0
  trans := fun _ _ _ => 1
  trans_nonneg := by intros; norm_num
  trans_sum := by intros; simp

noncomputable def boolBeta : Bool → ℝ := fun _ => 1 / 2

def boolPoint : Bool → ℝ := fun a => if a = false then 1 else 0

lemma boolBeta_policy : IsPolicy boolBeta := by
  constructor
  · intro a; norm_num [boolBeta]
  · norm_num [boolBeta, Fintype.sum_bool]

lemma boolBeta_pos : ∀ a, 0 < boolBeta a := by
  intro a; norm_num [boolBeta]

lemma boolPoint_policy : IsPolicy boolPoint := by
  constructor
  · intro a; cases a <;> norm_num [boolPoint]
  · norm_num [boolPoint, Fintype.sum_bool]

lemma trueIter_zeroMDP (n : ℕ) : TrueIter zeroMDP (fun _ _ => 1) (1 / 2) 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [TrueIter]
    unfold Bellman
    rw [ih]
    simp [zeroMDP, PolicyExp]
    rfl

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  let M : MDPStruct Unit Bool := zeroMDP
  let π : Unit → Bool → ℝ := fun _ a => boolPoint a
  let β : Unit → Bool → ℝ := fun _ a => boolBeta a
  let ν : Unit → Bool → ℝ := fun _ a => boolPoint a
  have hπ : IsPolicyFamily π := by intro s; exact boolPoint_policy
  have hβ : IsPolicyFamily β := by intro s; exact boolBeta_policy
  have hβpos : ∀ s a, 0 < β s a := by
    intro s a
    exact boolBeta_pos a
  have hν : IsPolicyFamily ν := by intro s; exact boolPoint_policy
  have hπν : ∀ s a, π s a = ν s a := by intros; rfl
  have hguarantee : ∀ s, PolicyExp (π s) (NuCQLIter M π β ν (1 / 2) 1 0 (1 + 1) s) ≤
      PolicyExp (π s) (TrueIter M π (1 / 2) 0 (1 + 1) s) := by
    intro s
    rw [nuCQLIter_eq_true M π β ν (1 / 2) 1 0 hπν]
  have heq := h Unit Bool M π β ν 0 (1 / 2) 1 1 hπ hβ hβpos hν
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hguarantee
  have hne : ν ≠ β := by
    intro heqb
    have hv := congrFun (congrFun heqb ()) false
    norm_num [ν, β, boolPoint, boolBeta] at hv
  exact hne heq

noncomputable def TrueIterSeq {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : ℕ → S → A → ℝ) (γ : ℝ) (q0 : S → A → ℝ) :
    ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => Bellman M (π n) γ (TrueIterSeq M π γ q0 n)

noncomputable def CQLIterConst {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π β : ℕ → S → A → ℝ) (μ : ℕ → S → A → ℝ)
    (γ α : ℝ) (q0 : S → A → ℝ) : ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => fun s a => Bellman M (π n) γ (CQLIterConst M π β μ γ α q0 n) s a -
      α * ((μ n s a - β n s a) / β n s a)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : MDPStruct S A) (π β μ : ℕ → S → A → ℝ) (q0 : S → A → ℝ)
    (γ : ℝ) (k : ℕ),
    (∀ n, IsPolicyFamily (π n)) → (∀ n, IsPolicyFamily (β n)) →
    (∀ n s a, 0 < β n s a) → (∀ n, IsPolicyFamily (μ n)) →
    0 < γ → γ < 1 →
    ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α → ∀ s,
      PolicyExp (β k s) (CQLIterConst M π β μ γ α q0 k s) -
          PolicyExp (μ k s) (CQLIterConst M π β μ γ α q0 k s) >
        PolicyExp (β k s) (TrueIterSeq M π γ q0 k s) -
          PolicyExp (μ k s) (TrueIterSeq M π γ q0 k s)

lemma bellman_zeroMDP
    (π : Unit → Bool → ℝ) (γ : ℝ) (q : Unit → Bool → ℝ) (hq : q = 0) :
    Bellman zeroMDP π γ q = 0 := by
  unfold Bellman
  rw [hq]
  simp [zeroMDP, PolicyExp]
  rfl

lemma trueIterSeq_zeroMDP (π : ℕ → Unit → Bool → ℝ) (n : ℕ) :
    TrueIterSeq zeroMDP π (1 / 2) 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [TrueIterSeq, bellman_zeroMDP (π n) (1 / 2) _ ih]

lemma cqlIterConst_zeroMDP (π β μ : ℕ → Unit → Bool → ℝ)
    (hμβ : ∀ n s a, μ n s a = β n s a) (α : ℝ) (n : ℕ) :
    CQLIterConst zeroMDP π β μ (1 / 2) α 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CQLIterConst, bellman_zeroMDP (π n) (1 / 2) _ ih]
    simp [hμβ]
    rfl

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let π : ℕ → Unit → Bool → ℝ := fun _ _ a => boolBeta a
  let β : ℕ → Unit → Bool → ℝ := fun _ _ a => boolBeta a
  let μ : ℕ → Unit → Bool → ℝ := fun _ _ a => boolBeta a
  have hπ : ∀ n, IsPolicyFamily (π n) := by intro n s; exact boolBeta_policy
  have hβ : ∀ n, IsPolicyFamily (β n) := by intro n s; exact boolBeta_policy
  have hβpos : ∀ n s a, 0 < β n s a := by
    intro n s a
    exact boolBeta_pos a
  have hμ : ∀ n, IsPolicyFamily (μ n) := by intro n s; exact boolBeta_policy
  have hμβ : ∀ n s a, μ n s a = β n s a := by intros; rfl
  obtain ⟨α₀, hα₀⟩ := h Unit Bool zeroMDP π β μ 0 (1 / 2) 0 hπ hβ hβpos hμ
    (by norm_num) (by norm_num)
  have hg := hα₀ α₀ le_rfl ()
  rw [cqlIterConst_zeroMDP π β μ hμβ α₀ 0,
    trueIterSeq_zeroMDP π 0] at hg
  norm_num [PolicyExp] at hg

noncomputable def D1A0 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (F : Matrix ι κ ℝ) (D : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  F * (F.transpose * D * F)⁻¹ * F.transpose

noncomputable def D1Delta {ι : Type} [Fintype ι] (π β : ι → ℝ) : ι → ℝ :=
  fun a => π a / β a - 1

noncomputable def D1Qhat {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (F : Matrix ι κ ℝ) (D : Matrix ι ι ℝ) (π β target : ι → ℝ) (α : ℝ) : ι → ℝ :=
  (D1A0 F D * D).mulVec (target - α • D1Delta π β)

noncomputable def D1Numerator {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (F : Matrix ι κ ℝ) (D : Matrix ι ι ℝ) (target : ι → ℝ) : ι → ℝ :=
  D.transpose.mulVec ((D1A0 F D - 1).mulVec target)

noncomputable def D1Denominator {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (F : Matrix ι κ ℝ) (D : Matrix ι ι ℝ) (π β : ι → ℝ) : ι → ℝ :=
  D.transpose.mulVec ((D1A0 F D).mulVec (D.mulVec (D1Delta π β)))

noncomputable def D1Threshold {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (F : Matrix ι κ ℝ) (D : Matrix ι ι ℝ) (π β target : ι → ℝ) (a : ι) : ℝ :=
  max (D1Numerator F D target a / D1Denominator F D π β a) 0

def claim_3 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ]
    (F : Matrix ι κ ℝ) (D : Matrix ι ι ℝ) (β π target : ι → ℝ) (α : ℝ),
    (∀ i j, i ≠ j → D i j = 0) → (∀ i, 0 < D i i) →
    IsPolicy β → (∀ a, 0 < β a) → IsPolicy π →
    IsUnit (F.transpose * D * F) →
    (∀ a, α ≥ D1Threshold F D π β target a) →
    dotProduct π (D1Qhat F D π β target α) ≤ dotProduct π target

abbrev D1Act := Fin 2

noncomputable def d1beta : D1Act → ℝ := ![1 / 2, 1 / 2]
noncomputable def d1pi : D1Act → ℝ := ![3 / 4, 1 / 4]
noncomputable def d1F : Matrix D1Act (Fin 1) ℝ := !![1; 2]
noncomputable def d1D : Matrix D1Act D1Act ℝ := !![1 / 2, 0; 0, 1 / 2]
noncomputable def d1gram : Matrix (Fin 1) (Fin 1) ℝ := d1F.transpose * d1D * d1F
noncomputable def d1gramInv : Matrix (Fin 1) (Fin 1) ℝ := !![2 / 5]

lemma d1beta_policy : IsPolicy d1beta := by
  constructor
  · intro a; fin_cases a <;> norm_num [d1beta]
  · norm_num [d1beta, Fin.sum_univ_two]

lemma d1beta_pos : ∀ a, 0 < d1beta a := by
  intro a; fin_cases a <;> norm_num [d1beta]

lemma d1pi_policy : IsPolicy d1pi := by
  constructor
  · intro a; fin_cases a <;> norm_num [d1pi]
  · norm_num [d1pi, Fin.sum_univ_two]

lemma d1gram_eq : d1gram = !![5 / 2] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [d1gram, d1F, d1D, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_one]

lemma d1gram_mul_inv : d1gram * d1gramInv = 1 := by
  rw [d1gram_eq]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [d1gramInv]

lemma d1inv_mul_gram : d1gramInv * d1gram = 1 := by
  rw [d1gram_eq]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [d1gramInv]

lemma d1gram_isUnit : IsUnit d1gram := by
  exact isUnit_iff_exists_inv.mpr ⟨d1gramInv, d1gram_mul_inv⟩

lemma d1A0_eq : D1A0 d1F d1D = !![2 / 5, 4 / 5; 4 / 5, 8 / 5] := by
  have hinv : (d1F.transpose * d1D * d1F)⁻¹ = d1gramInv := by
    rw [show d1F.transpose * d1D * d1F = d1gram from rfl,
      Matrix.inv_eq_right_inv d1gram_mul_inv]
  rw [D1A0, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [d1F, d1gramInv, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one]

lemma d1projection_eq : D1A0 d1F d1D * d1D = !![1 / 5, 2 / 5; 2 / 5, 4 / 5] := by
  rw [d1A0_eq]
  norm_num [d1D, Matrix.mul_apply]

lemma d1delta_eq : D1Delta d1pi d1beta = ![1 / 2, -1 / 2] := by
  funext a
  fin_cases a <;> norm_num [D1Delta, d1pi, d1beta]

lemma d1qhat_one : D1Qhat d1F d1D d1pi d1beta 0 1 = ![1 / 10, 1 / 5] := by
  rw [D1Qhat, d1projection_eq]
  ext a
  fin_cases a <;>
    norm_num [D1Delta, d1pi, d1beta,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]

lemma d1vhat_one : dotProduct d1pi (D1Qhat d1F d1D d1pi d1beta 0 1) = 1 / 8 := by
  rw [d1qhat_one]
  norm_num [d1pi, dotProduct, Fin.sum_univ_two]

lemma d1numerator_zero : D1Numerator d1F d1D 0 = 0 := by
  norm_num [D1Numerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma d1denominator_eq : D1Denominator d1F d1D d1pi d1beta = ![-1 / 20, -1 / 10] := by
  rw [D1Denominator, d1A0_eq]
  funext i
  fin_cases i <;> norm_num [d1D, D1Delta, d1pi, d1beta,
    Matrix.mul_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
    Fin.sum_univ_two]

lemma d1threshold_zero : ∀ a, D1Threshold d1F d1D d1pi d1beta 0 a = 0 := by
  intro a
  norm_num [D1Threshold, d1numerator_zero, d1denominator_eq]

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have hdiag : ∀ i j : D1Act, i ≠ j → d1D i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [d1D] at *
  have hpos : ∀ i : D1Act, 0 < d1D i i := by
    intro i; fin_cases i <;> norm_num [d1D]
  have hthreshold : ∀ a, (1 : ℝ) ≥ D1Threshold d1F d1D d1pi d1beta 0 a := by
    intro a
    rw [d1threshold_zero]
    norm_num
  have hle := h (Fin 2) (Fin 1) d1F d1D d1beta d1pi 0 1 hdiag hpos
    d1beta_policy d1beta_pos d1pi_policy d1gram_isUnit hthreshold
  rw [d1vhat_one] at hle
  norm_num at hle

noncomputable def CQLPenaltySelf {A : Type} [Fintype A] (p β : A → ℝ) : ℝ :=
  ∑ a, p a * (p a / β a - 1)

noncomputable def CQLStatePenaltySelf {S A : Type} [Fintype S] [Fintype A]
    (π β : S → A → ℝ) (s : S) : ℝ := CQLPenaltySelf (π s) (β s)

noncomputable def CQLPenalizedObjective {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π β : S → A → ℝ) (d0 : S → ℝ) (γ α : ℝ) : ℝ :=
  DiscountedReturn M π d0 γ - α / (1 - γ) *
    ∑ s, DiscountedOccupancy M π d0 γ s * CQLStatePenaltySelf π β s

noncomputable def safeP : ℝ := 1 / 1000
noncomputable def safeA : ℝ := safeP / 10
noncomputable def safeGamma : ℝ := 1 / 2
noncomputable def safeAlpha : ℝ := safeA / 5

def safeCounts : Bool → Bool → ℕ
  | false, false => 300
  | false, true => 100
  | true, false => 1
  | true, true => 1

def safeStateCount (s : Bool) : ℕ := ∑ a, safeCounts s a

noncomputable def safeBeta (s : Bool) (a : Bool) : ℝ :=
  (safeCounts s a : ℝ) / (safeStateCount s : ℝ)

noncomputable def safeM : MDPStruct Bool Bool where
  reward s a := if s = false then (if a = false then safeA else 0) else safeP
  trans s a s' :=
    if s = false then
      if a = false then (if s' = false then 1 else 0) else (if s' = true then 1 else 0)
    else (if s' = true then 1 else 0)
  trans_nonneg := by intro s a s'; cases s <;> cases a <;> cases s' <;> norm_num [safeA, safeP]
  trans_sum := by intro s a; cases s <;> cases a <;> norm_num [Fintype.sum_bool]

noncomputable def safeMhat : MDPStruct Bool Bool where
  reward s a := if s = false then (if a = false then safeA else 0) else 0
  trans := safeM.trans
  trans_nonneg := safeM.trans_nonneg
  trans_sum := safeM.trans_sum

noncomputable def safePiStar : Bool → Bool → ℝ
  | false, false => 1
  | false, true => 0
  | true, a => 1 / 2

noncomputable def safeRho : Bool → ℝ := fun s => if s = false then 1 else 0

lemma safeStateCount_false : safeStateCount false = 400 := by
  norm_num [safeStateCount, safeCounts, Fintype.sum_bool]

lemma safeStateCount_true : safeStateCount true = 2 := by
  norm_num [safeStateCount, safeCounts, Fintype.sum_bool]

lemma safeBeta_false : safeBeta false = (fun a => if a then 1 / 4 else 3 / 4) := by
  funext a
  cases a <;> norm_num [safeBeta, safeCounts, safeStateCount_false]

lemma safeBeta_true : safeBeta true = (fun _ => 1 / 2) := by
  funext a
  cases a <;> norm_num [safeBeta, safeCounts, safeStateCount_true]

lemma safeBeta_policy (s : Bool) : IsPolicy (safeBeta s) := by
  cases s
  · rw [safeBeta_false]
    constructor
    · intro a; cases a <;> norm_num
    · norm_num [Fintype.sum_bool]
  · rw [safeBeta_true]
    constructor
    · intro a; norm_num
    · norm_num [Fintype.sum_bool]

lemma safeBeta_pos (s : Bool) (a : Bool) : 0 < safeBeta s a := by
  cases s <;> cases a <;>
    norm_num [safeBeta, safeCounts, safeStateCount_false, safeStateCount_true]

lemma safePiStar_policy (s : Bool) : IsPolicy (safePiStar s) := by
  cases s
  · constructor
    · intro a; cases a <;> norm_num [safePiStar]
    · norm_num [safePiStar, Fintype.sum_bool]
  · constructor
    · intro a; norm_num [safePiStar]
    · norm_num [safePiStar, Fintype.sum_bool]

lemma safeRho_nonneg (s : Bool) : 0 ≤ safeRho s := by
  cases s <;> norm_num [safeRho]

lemma safeRho_sum : ∑ s, safeRho s = 1 := by
  norm_num [safeRho, Fintype.sum_bool]

lemma safeP_pos : 0 < safeP := by norm_num [safeP]
lemma safeA_pos : 0 < safeA := by norm_num [safeA, safeP]

lemma safe_x_le_one (π : Bool → Bool → ℝ) (hπ : IsPolicyFamily π) :
    π false false ≤ 1 := by
  have hsum : π false false + π false true = 1 := by
    simpa [add_comm] using (hπ false).2
  have hnonneg := (hπ false).1 true
  linarith

lemma safe_distIter (π : Bool → Bool → ℝ) (hπ : IsPolicyFamily π) (n : ℕ) :
    DistIter safeRho (PolicyKernel safeMhat π) n false = (π false false) ^ n ∧
    DistIter safeRho (PolicyKernel safeMhat π) n true = 1 - (π false false) ^ n := by
  induction n with
  | zero =>
    constructor <;> simp [DistIter, safeRho]
  | succ n ih =>
    have hsum : π false false + π false true = 1 := by
      simpa [add_comm] using (hπ false).2
    have hsum_true : π true false + π true true = 1 := by
      simpa [add_comm] using (hπ true).2
    constructor
    · rw [DistIter]
      change PushDist (DistIter safeRho (PolicyKernel safeMhat π) n)
        (PolicyKernel safeMhat π) false = _
      unfold PushDist
      simp only [Fintype.sum_bool]
      rw [ih.1, ih.2]
      simp [PolicyKernel, safeMhat, safeM,
        Fintype.sum_bool, hsum, pow_succ]
    · rw [DistIter]
      change PushDist (DistIter safeRho (PolicyKernel safeMhat π) n)
        (PolicyKernel safeMhat π) true = _
      unfold PushDist
      simp only [Fintype.sum_bool]
      rw [ih.1, ih.2]
      simp [PolicyKernel, safeMhat, safeM,
        Fintype.sum_bool, hsum, hsum_true, pow_succ]
      linear_combination (1 - (π false false) ^ n) * hsum_true +
        (π false false) ^ n * hsum

lemma safe_occ_false (π : Bool → Bool → ℝ) (hπ : IsPolicyFamily π) :
    DiscountedOccupancy safeMhat π safeRho safeGamma false =
      1 / (2 - π false false) := by
  have hx0 : 0 ≤ π false false := (hπ false).1 false
  have hx1 : π false false ≤ 1 := safe_x_le_one π hπ
  have hg : |safeGamma * π false false| < 1 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num [safeGamma]) hx0)]
    have hγ : safeGamma = 1 / 2 := rfl
    rw [hγ]
    nlinarith
  unfold DiscountedOccupancy
  simp_rw [safe_distIter π hπ]
  change (1 - safeGamma) * ∑' n : ℕ, safeGamma ^ n * (π false false) ^ n = _
  have hpow : (fun n : ℕ => safeGamma ^ n * (π false false) ^ n) =
      (fun n : ℕ => (safeGamma * π false false) ^ n) := by
    funext n
    rw [mul_pow]
  rw [hpow, tsum_geometric_of_norm_lt_one hg]
  norm_num [safeGamma]
  field_simp

lemma safe_occ_true (π : Bool → Bool → ℝ) (hπ : IsPolicyFamily π) :
    DiscountedOccupancy safeMhat π safeRho safeGamma true =
      1 - 1 / (2 - π false false) := by
  have hx0 : 0 ≤ π false false := (hπ false).1 false
  have hx1 : π false false ≤ 1 := safe_x_le_one π hπ
  have hg : |safeGamma * π false false| < 1 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num [safeGamma]) hx0)]
    norm_num [safeGamma]
    nlinarith
  have hg' : ‖safeGamma * π false false‖ < 1 := by
    simpa [Real.norm_eq_abs] using hg
  have hγ' : ‖safeGamma‖ < 1 := by
    norm_num [safeGamma, Real.norm_eq_abs]
  have hsum : DiscountedOccupancy safeMhat π safeRho safeGamma false +
      DiscountedOccupancy safeMhat π safeRho safeGamma true = 1 := by
    unfold DiscountedOccupancy
    simp_rw [safe_distIter π hπ]
    rw [← mul_add]
    have hx : Summable (fun n : ℕ => safeGamma ^ n * (π false false) ^ n) := by
      simpa only [mul_pow] using summable_geometric_of_norm_lt_one hg'
    have hγ : Summable (fun n : ℕ => safeGamma ^ n) :=
      summable_geometric_of_norm_lt_one hγ'
    have hrest : Summable (fun n : ℕ => safeGamma ^ n * (1 - (π false false) ^ n)) :=
      by simpa only [mul_sub, mul_one] using hγ.sub hx
    calc
      (1 - safeGamma) * ((∑' n : ℕ, safeGamma ^ n * (π false false) ^ n) +
          (∑' n : ℕ, safeGamma ^ n * (1 - (π false false) ^ n))) =
        (1 - safeGamma) * (∑' n : ℕ, safeGamma ^ n) := by
          congr 1
          calc
            (∑' n : ℕ, safeGamma ^ n * (π false false) ^ n) +
                (∑' n : ℕ, safeGamma ^ n * (1 - (π false false) ^ n)) =
              ∑' n : ℕ, (safeGamma ^ n * (π false false) ^ n +
                safeGamma ^ n * (1 - (π false false) ^ n)) := (Summable.tsum_add hx hrest).symm
            _ = ∑' n : ℕ, safeGamma ^ n := by
              apply tsum_congr
              intro n
              ring
      _ = (1 - safeGamma) * (1 - safeGamma)⁻¹ := by
        rw [tsum_geometric_of_norm_lt_one hγ']
      _ = 1 := by
        have hne : 1 - safeGamma ≠ 0 := by norm_num [safeGamma]
        exact mul_inv_cancel₀ hne
  rw [safe_occ_false π hπ] at hsum
  linarith

lemma safe_reward_mhat (π : Bool → Bool → ℝ) :
    PolicyReward safeMhat π false = π false false * safeA ∧
    PolicyReward safeMhat π true = 0 := by
  constructor <;> simp [PolicyReward, safeMhat, safeM, Fintype.sum_bool]

lemma safe_return_mhat (π : Bool → Bool → ℝ) (hπ : IsPolicyFamily π) :
    DiscountedReturn safeMhat π safeRho safeGamma =
      2 * safeA * π false false / (2 - π false false) := by
  have hx0 : 0 ≤ π false false := (hπ false).1 false
  have hx1 : π false false ≤ 1 := safe_x_le_one π hπ
  have hg : |safeGamma * π false false| < 1 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num [safeGamma]) hx0)]
    norm_num [safeGamma]
    nlinarith
  change (∑' n : ℕ, safeGamma ^ n *
    ∑ s, DistIter safeRho (PolicyKernel safeMhat π) n s * PolicyReward safeMhat π s) = _
  simp only [Fintype.sum_bool]
  simp_rw [safe_distIter π hπ, safe_reward_mhat π]
  simp only [mul_zero, zero_add]
  have hterm : (fun n : ℕ => safeGamma ^ n *
      ((π false false) ^ n * (π false false * safeA))) =
      (fun n : ℕ => (safeGamma * π false false) ^ n * (π false false * safeA)) := by
    funext n
    rw [mul_pow]
    ring
  rw [hterm, tsum_mul_right, tsum_geometric_of_norm_lt_one (by
    simpa [Real.norm_eq_abs] using hg)]
  norm_num [safeGamma]
  field_simp

lemma cql_penalty_nonneg {A : Type} [Fintype A] (p β : A → ℝ)
    (hp : IsPolicy p) (hβ : IsPolicy β) (hpos : ∀ a, 0 < β a) :
    0 ≤ CQLPenaltySelf p β := by
  have hid : CQLPenaltySelf p β = ∑ a, (p a - β a) ^ 2 / β a := by
    unfold CQLPenaltySelf
    have hleft : ∀ a, p a * (p a / β a - 1) = p a ^ 2 / β a - p a := by
      intro a
      have hb : β a ≠ 0 := ne_of_gt (hpos a)
      field_simp [hb]
    have hright : ∀ a, (p a - β a) ^ 2 / β a =
        p a ^ 2 / β a - 2 * p a + β a := by
      intro a
      have hb : β a ≠ 0 := ne_of_gt (hpos a)
      field_simp [hb]
      ring
    simp_rw [hleft, hright]
    have htwo : (∑ a, 2 * p a) = 2 := by
      rw [← Finset.mul_sum, hp.2]
      norm_num
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hβ.2, htwo]
    norm_num
    ring
  rw [hid]
  exact Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (le_of_lt (hpos a))

lemma safe_penalty_false (π : Bool → Bool → ℝ) (hπ : IsPolicyFamily π) :
    CQLStatePenaltySelf π safeBeta false =
      16 * (π false false) ^ 2 / 3 - 8 * π false false + 3 := by
  have hsum : π false false + π false true = 1 := by
    simpa [add_comm] using (hπ false).2
  have htrue : π false true = 1 - π false false := by linarith
  simp [CQLStatePenaltySelf, CQLPenaltySelf, safeBeta_false, Fintype.sum_bool, htrue]
  ring

lemma safe_penalty_true_nonneg (π : Bool → Bool → ℝ) (hπ : IsPolicyFamily π) :
    0 ≤ CQLStatePenaltySelf π safeBeta true := by
  exact cql_penalty_nonneg (π true) (safeBeta true) (hπ true)
    (safeBeta_policy true) (safeBeta_pos true)

lemma safePiStar_penalty_false : CQLStatePenaltySelf safePiStar safeBeta false = 1 / 3 := by
  norm_num [CQLStatePenaltySelf, CQLPenaltySelf, safePiStar, safeBeta_false, Fintype.sum_bool]

lemma safePiStar_penalty_true : CQLStatePenaltySelf safePiStar safeBeta true = 0 := by
  norm_num [CQLStatePenaltySelf, CQLPenaltySelf, safePiStar, safeBeta_true, Fintype.sum_bool]

lemma safe_reward_m (π : Bool → Bool → ℝ) (hπ : IsPolicyFamily π) :
    PolicyReward safeM π false = π false false * safeA ∧
    PolicyReward safeM π true = safeP := by
  constructor
  · simp [PolicyReward, safeM, Fintype.sum_bool]
  · simp only [PolicyReward, safeM, Fintype.sum_bool]
    norm_num
    rw [← add_mul]
    have hsum : π true true + π true false = 1 := by
      simpa [add_comm] using (hπ true).2
    rw [hsum, one_mul]

set_option maxHeartbeats 1000000 in
lemma safe_return_m (π : Bool → Bool → ℝ) (hπ : IsPolicyFamily π) :
    DiscountedReturn safeM π safeRho safeGamma =
      2 * safeA * π false false / (2 - π false false) +
        2 * safeP * (1 - 1 / (2 - π false false)) := by
  have hx0 : 0 ≤ π false false := (hπ false).1 false
  have hx1 : π false false ≤ 1 := safe_x_le_one π hπ
  have hg : |safeGamma * π false false| < 1 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num [safeGamma]) hx0)]
    norm_num [safeGamma]
    nlinarith
  have hg' : ‖safeGamma * π false false‖ < 1 := by
    simpa [Real.norm_eq_abs] using hg
  have hγ' : ‖safeGamma‖ < 1 := by
    norm_num [safeGamma, Real.norm_eq_abs]
  have hx : Summable (fun n : ℕ => safeGamma ^ n * (π false false) ^ n) := by
    simpa only [mul_pow] using summable_geometric_of_norm_lt_one hg'
  have hγ : Summable (fun n : ℕ => safeGamma ^ n) :=
    summable_geometric_of_norm_lt_one hγ'
  change (∑' n : ℕ, safeGamma ^ n *
    ∑ s, DistIter safeRho (PolicyKernel safeM π) n s * PolicyReward safeM π s) = _
  have hk : PolicyKernel safeM π = PolicyKernel safeMhat π := by
    funext s s'
    simp [PolicyKernel, safeM, safeMhat]
  rw [hk]
  simp only [Fintype.sum_bool]
  simp_rw [safe_distIter π hπ, safe_reward_m π hπ]
  have hγP : Summable (fun n : ℕ => safeGamma ^ n * safeP) := hγ.mul_right safeP
  have hxP : Summable (fun n : ℕ => (safeGamma * π false false) ^ n * safeP) := by
    simpa only [mul_pow] using hx.mul_right safeP
  have hxA : Summable (fun n : ℕ =>
      (safeGamma * π false false) ^ n * (π false false * safeA)) := by
    simpa only [mul_pow] using hx.mul_right (π false false * safeA)
  have hsplit : (fun n : ℕ => safeGamma ^ n *
      ((1 - (π false false) ^ n) * safeP +
      (π false false) ^ n * (π false false * safeA))) =
      (fun n : ℕ => safeGamma ^ n * safeP -
        (safeGamma * π false false) ^ n * safeP +
        (safeGamma * π false false) ^ n * (π false false * safeA)) := by
    funext n
    rw [mul_pow]
    ring
  rw [hsplit, Summable.tsum_add (hγP.sub hxP) hxA]
  rw [Summable.tsum_sub hγP hxP]
  rw [tsum_mul_right, tsum_mul_right, tsum_mul_right,
    tsum_geometric_of_norm_lt_one hg', tsum_geometric_of_norm_lt_one hγ']
  norm_num [safeGamma]
  field_simp
  ring

noncomputable def safeF (x : ℝ) : ℝ :=
  (2 * safeA * x - 2 * safeAlpha * (16 * x ^ 2 / 3 - 8 * x + 3)) / (2 - x)

lemma safeF_le_one (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : safeF x ≤ safeF 1 := by
  have hden : 0 < 2 - x := by linarith
  have hdiff : safeF 1 - safeF x =
      safeA * (2 * (1 - x) * (37 - 16 * x)) / (15 * (2 - x)) := by
    unfold safeF safeAlpha
    field_simp [ne_of_gt hden]
    ring
  have hnonneg : 0 ≤ safeA * (2 * (1 - x) * (37 - 16 * x)) / (15 * (2 - x)) := by
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (le_of_lt safeA_pos)
    apply mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx1))
    nlinarith
  linarith

lemma safePiStar_objective :
    CQLPenalizedObjective safeMhat safePiStar safeBeta safeRho safeGamma safeAlpha =
      safeF 1 := by
  have hπ : IsPolicyFamily safePiStar := safePiStar_policy
  unfold CQLPenalizedObjective
  simp only [Fintype.sum_bool]
  rw [safe_return_mhat safePiStar hπ, safe_occ_false safePiStar hπ,
    safe_occ_true safePiStar hπ, safePiStar_penalty_false, safePiStar_penalty_true]
  norm_num [safePiStar, safeGamma, safeAlpha, safeF, safeA, safeP, Fintype.sum_bool]

lemma safe_objective_le_F (π : Bool → Bool → ℝ) (hπ : IsPolicyFamily π) :
    CQLPenalizedObjective safeMhat π safeBeta safeRho safeGamma safeAlpha ≤
      safeF (π false false) := by
  let x := π false false
  have hx0 : 0 ≤ x := (hπ false).1 false
  have hx1 : x ≤ 1 := safe_x_le_one π hπ
  have hden : 0 < 2 - x := by dsimp [x]; linarith
  have hfrac : 1 / (2 - x) ≤ 1 := (div_le_one hden).2 (by linarith)
  have hocc1 : 0 ≤ 1 - 1 / (2 - x) := by linarith
  have hpen1 : 0 ≤ CQLStatePenaltySelf π safeBeta true := safe_penalty_true_nonneg π hπ
  have hα : 0 ≤ safeAlpha := by norm_num [safeAlpha, safeA, safeP]
  unfold CQLPenalizedObjective
  simp only [Fintype.sum_bool]
  rw [safe_return_mhat π hπ, safe_occ_false π hπ, safe_occ_true π hπ,
    safe_penalty_false π hπ]
  unfold safeF
  change 2 * safeA * (π false false) / (2 - π false false) -
      safeAlpha / (1 - safeGamma) *
      (((1 - 1 / (2 - π false false)) * CQLStatePenaltySelf π safeBeta true) +
        (1 / (2 - π false false)) *
          (16 * (π false false) ^ 2 / 3 - 8 * π false false + 3)) ≤
    (2 * safeA * (π false false) -
      2 * safeAlpha * (16 * (π false false) ^ 2 / 3 - 8 * π false false + 3)) /
        (2 - π false false)
  have hterm : 0 ≤ (1 - 1 / (2 - x)) * CQLStatePenaltySelf π safeBeta true :=
    mul_nonneg hocc1 hpen1
  have hg_eq : safeAlpha / (1 - safeGamma) = 2 * safeAlpha := by
    norm_num [safeGamma]
    ring
  rw [hg_eq]
  change 2 * safeA * x / (2 - x) - 2 * safeAlpha *
      (((1 - 1 / (2 - x)) * CQLStatePenaltySelf π safeBeta true) +
        (1 / (2 - x)) * (16 * x ^ 2 / 3 - 8 * x + 3)) ≤
    (2 * safeA * x - 2 * safeAlpha * (16 * x ^ 2 / 3 - 8 * x + 3)) / (2 - x)
  have hnonneg : 0 ≤ 2 * safeAlpha * (1 - x) * CQLStatePenaltySelf π safeBeta true := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα)
      (sub_nonneg.mpr hx1)) hpen1
  have hid :
      2 * safeA * x / (2 - x) - 2 * safeAlpha *
          (((1 - 1 / (2 - x)) * CQLStatePenaltySelf π safeBeta true) +
            (1 / (2 - x)) * (16 * x ^ 2 / 3 - 8 * x + 3)) =
        (2 * safeA * x - 2 * safeAlpha * (16 * x ^ 2 / 3 - 8 * x + 3) -
          2 * safeAlpha * (1 - x) * CQLStatePenaltySelf π safeBeta true) / (2 - x) := by
    field_simp [ne_of_gt hden]
    ring
  rw [hid]
  apply div_le_div_of_nonneg_right _ (le_of_lt hden)
  linarith

lemma safePiStar_maximizes :
    Maximizes (CQLPenalizedObjective safeMhat · safeBeta safeRho safeGamma safeAlpha)
      safePiStar := by
  constructor
  · exact safePiStar_policy
  · intro π hπ
    change CQLPenalizedObjective safeMhat π safeBeta safeRho safeGamma safeAlpha ≤
      CQLPenalizedObjective safeMhat safePiStar safeBeta safeRho safeGamma safeAlpha
    rw [safePiStar_objective]
    exact (safe_objective_le_F π hπ).trans (safeF_le_one _ ((hπ false).1 false)
      (safe_x_le_one π hπ))

noncomputable def EmpiricalReward {S A : Type} [Fintype S] [Fintype A]
    (counts : S → A → ℕ) (samples : ∀ s a, Fin (counts s a) → ℝ) (s : S) (a : A) : ℝ :=
  (∑ i, samples s a i) / (counts s a : ℝ)

noncomputable def EmpiricalTrans {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (counts : S → A → ℕ) (next : ∀ s a, Fin (counts s a) → S) (s : S) (a : A) (s' : S) : ℝ :=
  (∑ i, if next s a i = s' then 1 else 0) / (counts s a : ℝ)

def IsEmpiricalMDP {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (Mhat : MDPStruct S A) (counts : S → A → ℕ) : Prop :=
  ∃ (samples : ∀ s a, Fin (counts s a) → ℝ) (next : ∀ s a, Fin (counts s a) → S),
    (∀ s a, 0 < counts s a) ∧
    Mhat.reward = EmpiricalReward counts samples ∧
    Mhat.trans = EmpiricalTrans counts next

noncomputable def SamplingTerm {S A : Type} [Fintype S] [Fintype A]
    (M Mhat : MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ)
    (γ Cr CT Rmax : ℝ) (counts : S → A → ℕ) : ℝ :=
  (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
    ∑ s, DiscountedOccupancy Mhat π ρ γ s *
      (Real.sqrt (Fintype.card A) / Real.sqrt ((∑ a, counts s a : ℕ) : ℝ) *
        Real.sqrt (CQLStatePenaltySelf π β s + 1))

def claim_7 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [Nonempty S] [Nonempty A]
    (M Mhat : MDPStruct S A) (β πstar : S → A → ℝ) (ρ : S → ℝ)
    (γ α Cr CT Rmax : ℝ) (counts : S → A → ℕ),
    IsPolicyFamily β → (∀ s a, 0 < β s a) → IsStateDist ρ →
    0 < γ → γ < 1 → 0 < α → 0 ≤ Cr → 0 ≤ CT → 0 ≤ Rmax →
    (∀ s a, |M.reward s a| ≤ Rmax) →
    IsEmpiricalMDP Mhat counts →
    (∀ s a, |Mhat.reward s a - M.reward s a| ≤ Cr / Real.sqrt (counts s a : ℝ)) →
    (∀ s a, (∑ s', |Mhat.trans s a s' - M.trans s a s'|) ≤
      CT / Real.sqrt (counts s a : ℝ)) →
    Maximizes (CQLPenalizedObjective Mhat · β ρ γ α) πstar →
    DiscountedReturn M πstar ρ γ ≥ DiscountedReturn M β ρ γ -
      2 * SamplingTerm M Mhat πstar β ρ γ Cr CT Rmax counts +
        α / (1 - γ) * ∑ s, DiscountedOccupancy Mhat πstar ρ γ s *
          CQLStatePenaltySelf πstar β s

noncomputable def safeSamples : ∀ s a, Fin (safeCounts s a) → ℝ :=
  fun s a _ => if s = false then (if a = false then safeA else 0) else 0

noncomputable def safeNext : ∀ s a, Fin (safeCounts s a) → Bool :=
  fun s a _ => if s = false then (if a = false then false else true) else true

lemma safeCounts_pos (s : Bool) (a : Bool) : 0 < safeCounts s a := by
  cases s <;> cases a <;> norm_num [safeCounts]

lemma safeMhat_empirical : IsEmpiricalMDP safeMhat safeCounts := by
  refine ⟨safeSamples, safeNext, safeCounts_pos, ?_, ?_⟩
  · funext s a
    cases s <;> cases a <;>
      norm_num [EmpiricalReward, safeSamples, safeCounts, safeMhat, safeM]
  · funext s a s'
    cases s <;> cases a <;> cases s' <;>
      norm_num [EmpiricalTrans, safeNext, safeCounts, safeMhat, safeM]

lemma safe_reward_concentration :
    ∀ s a, |safeMhat.reward s a - safeM.reward s a| ≤
      safeP / Real.sqrt (safeCounts s a : ℝ) := by
  intro s a
  cases s <;> cases a <;>
    norm_num [safeMhat, safeM, safeCounts, safeP] <;> positivity

lemma safe_transition_concentration :
    ∀ s a, (∑ s', |safeMhat.trans s a s' - safeM.trans s a s'|) ≤
      (0 : ℝ) / Real.sqrt (safeCounts s a : ℝ) := by
  intro s a
  simp [safeMhat, safeM]

lemma safe_return_piStar_m : DiscountedReturn safeM safePiStar safeRho safeGamma = safeP / 5 := by
  have hπ : IsPolicyFamily safePiStar := safePiStar_policy
  rw [safe_return_m safePiStar hπ]
  norm_num [safePiStar, safeA, safeP, safeGamma]

lemma safe_return_beta_m : DiscountedReturn safeM safeBeta safeRho safeGamma = 13 * safeP / 25 := by
  have hβ : IsPolicyFamily safeBeta := safeBeta_policy
  have hx : safeBeta false false = 3 / 4 := by rw [safeBeta_false]; rfl
  rw [safe_return_m safeBeta hβ, hx]
  norm_num [safeA, safeP, safeGamma]

lemma safe_return_piStar_mhat :
    DiscountedReturn safeMhat safePiStar safeRho safeGamma = safeP / 5 := by
  have hπ : IsPolicyFamily safePiStar := safePiStar_policy
  rw [safe_return_mhat safePiStar hπ]
  norm_num [safePiStar, safeA, safeP, safeGamma]

lemma safe_return_beta_mhat :
    DiscountedReturn safeMhat safeBeta safeRho safeGamma = 3 * safeP / 25 := by
  have hβ : IsPolicyFamily safeBeta := safeBeta_policy
  have hx : safeBeta false false = 3 / 4 := by rw [safeBeta_false]; rfl
  rw [safe_return_mhat safeBeta hβ, hx]
  norm_num [safeA, safeP, safeGamma]

lemma safe_piStar_penalty_sum :
    (∑ s, DiscountedOccupancy safeMhat safePiStar safeRho safeGamma s *
      CQLStatePenaltySelf safePiStar safeBeta s) = 1 / 3 := by
  have hπ : IsPolicyFamily safePiStar := safePiStar_policy
  simp only [Fintype.sum_bool]
  rw [safe_occ_false safePiStar hπ, safe_occ_true safePiStar hπ,
    safePiStar_penalty_false, safePiStar_penalty_true]
  norm_num [safePiStar, Fintype.sum_bool]

lemma safe_samplingTerm :
    SamplingTerm safeM safeMhat safePiStar safeBeta safeRho safeGamma safeP 0 1 safeCounts =
      safeP * Real.sqrt (2 / 3) / 5 := by
  have hπ : IsPolicyFamily safePiStar := safePiStar_policy
  unfold SamplingTerm
  simp only [Fintype.sum_bool]
  rw [safe_occ_false safePiStar hπ, safe_occ_true safePiStar hπ,
    safePiStar_penalty_false, safePiStar_penalty_true]
  norm_num [safePiStar, safeGamma, safeP, safeCounts, safeStateCount_false,
    Fintype.sum_bool, Fintype.card_bool]
  ring

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  have hβ : IsPolicyFamily safeBeta := safeBeta_policy
  have hβpos : ∀ s a, 0 < safeBeta s a := safeBeta_pos
  have hρ : IsStateDist safeRho := ⟨safeRho_nonneg, safeRho_sum⟩
  have hrew : ∀ s a, |safeM.reward s a| ≤ (1 : ℝ) := by
    intro s a
    cases s <;> cases a <;> norm_num [safeM, safeA, safeP]
  have hresult := h Bool Bool safeM safeMhat safeBeta safePiStar safeRho
    safeGamma safeAlpha safeP 0 1 safeCounts hβ hβpos hρ
    (by norm_num [safeGamma]) (by norm_num [safeGamma])
    (by norm_num [safeAlpha, safeA, safeP]) (le_of_lt safeP_pos) (by norm_num) (by norm_num)
    hrew safeMhat_empirical safe_reward_concentration safe_transition_concentration
    safePiStar_maximizes
  rw [safe_return_piStar_m, safe_return_beta_m, safe_samplingTerm,
    safe_piStar_penalty_sum] at hresult
  have hsqrt_sq : (2 / 3 : ℝ) < (5 / 6) ^ 2 := by norm_num
  have hsqrt : Real.sqrt (2 / 3) < (5 / 6 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 hsqrt_sq
  norm_num [safeGamma, safeAlpha, safeA, safeP] at hresult
  have hsqrt' : Real.sqrt 2 / Real.sqrt 3 < (5 / 6 : ℝ) := by
    simpa [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) 3] using hsqrt
  nlinarith [safeP_pos, hsqrt']

noncomputable def EventProb {Ω : Type} [Fintype Ω] (prob : Ω → ℝ) (Good : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if Good ω then prob ω else 0

noncomputable def Zeta {Ω S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (Mhat : Ω → MDPStruct S A) (π β : S → A → ℝ)
    (ρ : S → ℝ) (γ Cr CT Rmax : ℝ) (counts : S → A → ℕ) (ω : Ω) : ℝ :=
  2 * SamplingTerm M (Mhat ω) π β ρ γ Cr CT Rmax counts -
    (DiscountedReturn (Mhat ω) π ρ γ - DiscountedReturn (Mhat ω) β ρ γ)

def claim_6 : Prop :=
  ∀ (Ω S A : Type) [Fintype Ω] [Fintype S] [Fintype A] [DecidableEq S]
    [Nonempty S] [Nonempty A]
    (prob : Ω → ℝ) (δ : ℝ) (Good : Ω → Prop)
    (M : MDPStruct S A) (Mhat : Ω → MDPStruct S A) (β πstar : S → A → ℝ)
    (ρ : S → ℝ) (γ α Cr CT Rmax : ℝ) (counts : S → A → ℕ),
    (∀ ω, 0 ≤ prob ω) → (∑ ω, prob ω = 1) → 0 < δ → δ < 1 →
    1 - δ ≤ EventProb prob Good →
    IsPolicyFamily β → (∀ s a, 0 < β s a) → IsStateDist ρ →
    0 < γ → γ < 1 → 0 < α → 0 ≤ Cr → 0 ≤ CT → 0 ≤ Rmax →
    (∀ s a, |M.reward s a| ≤ Rmax) →
    (∀ ω, Good ω → IsEmpiricalMDP (Mhat ω) counts) →
    (∀ ω, Good ω → ∀ s a, |(Mhat ω).reward s a - M.reward s a| ≤
      Cr / Real.sqrt (counts s a : ℝ)) →
    (∀ ω, Good ω → ∀ s a, (∑ s', |(Mhat ω).trans s a s' - M.trans s a s'|) ≤
      CT / Real.sqrt (counts s a : ℝ)) →
    (∀ ω, Good ω → Maximizes (CQLPenalizedObjective (Mhat ω) · β ρ γ α) πstar) →
    ∀ ω, Good ω → DiscountedReturn M πstar ρ γ ≥ DiscountedReturn M β ρ γ -
      Zeta M Mhat πstar β ρ γ Cr CT Rmax counts ω

noncomputable def safeProb (ω : Bool × Bool) : ℝ :=
  (if ω.1 then safeP else 1 - safeP) * (if ω.2 then safeP else 1 - safeP)

def safeGood (ω : Bool × Bool) : Prop := ω.1 = false ∧ ω.2 = false

noncomputable def safeMhatOf (ω : Bool × Bool) : MDPStruct Bool Bool where
  reward s a := if s = false then (if a = false then safeA else 0)
    else if a = false then (if ω.1 then safeP else 0) else (if ω.2 then safeP else 0)
  trans := safeM.trans
  trans_nonneg := safeM.trans_nonneg
  trans_sum := safeM.trans_sum

lemma safeProb_nonneg (ω : Bool × Bool) : 0 ≤ safeProb ω := by
  unfold safeProb
  cases ω with
  | mk r0 r1 => cases r0 <;> cases r1 <;> norm_num [safeP]

lemma safeProb_sum : (∑ ω, safeProb ω) = 1 := by
  rw [Fintype.sum_prod_type]
  simp [safeProb, Fintype.sum_bool]
  ring

lemma safeGood_prob : EventProb safeProb safeGood = (1 - safeP) ^ 2 := by
  classical
  unfold EventProb
  rw [Fintype.sum_prod_type]
  simp [EventProb, safeGood, safeProb, Fintype.sum_bool]
  ring

lemma safeGood_highprob : 1 - (1 / 2 : ℝ) ≤ EventProb safeProb safeGood := by
  rw [safeGood_prob]
  norm_num [safeP]

lemma safeMhatOf_good (ω : Bool × Bool) (hω : safeGood ω) : safeMhatOf ω = safeMhat := by
  rcases ω with ⟨r0, r1⟩
  dsimp [safeGood] at hω
  rcases hω with ⟨rfl, rfl⟩
  simp [safeMhatOf, safeMhat]

lemma safeMhatOf_empirical (ω : Bool × Bool) (hω : safeGood ω) :
    IsEmpiricalMDP (safeMhatOf ω) safeCounts := by
  rw [safeMhatOf_good ω hω]
  exact safeMhat_empirical

lemma safeMhatOf_reward_concentration (ω : Bool × Bool) (hω : safeGood ω) :
    ∀ s a, |(safeMhatOf ω).reward s a - safeM.reward s a| ≤
      safeP / Real.sqrt (safeCounts s a : ℝ) := by
  rw [safeMhatOf_good ω hω]
  exact safe_reward_concentration

lemma safeMhatOf_transition_concentration (ω : Bool × Bool) (hω : safeGood ω) :
    ∀ s a, (∑ s', |(safeMhatOf ω).trans s a s' - safeM.trans s a s'|) ≤
      (0 : ℝ) / Real.sqrt (safeCounts s a : ℝ) := by
  rw [safeMhatOf_good ω hω]
  exact safe_transition_concentration

lemma safeMhatOf_maximizes (ω : Bool × Bool) (hω : safeGood ω) :
    Maximizes (CQLPenalizedObjective (safeMhatOf ω) · safeBeta safeRho safeGamma safeAlpha)
      safePiStar := by
  rw [safeMhatOf_good ω hω]
  exact safePiStar_maximizes

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  have hβ : IsPolicyFamily safeBeta := safeBeta_policy
  have hβpos : ∀ s a, 0 < safeBeta s a := safeBeta_pos
  have hρ : IsStateDist safeRho := ⟨safeRho_nonneg, safeRho_sum⟩
  have hrew : ∀ s a, |safeM.reward s a| ≤ (1 : ℝ) := by
    intro s a
    cases s <;> cases a <;> norm_num [safeM, safeA, safeP]
  have hresult := h (Bool × Bool) Bool Bool safeProb (1 / 2) safeGood safeM safeMhatOf
    safeBeta safePiStar safeRho safeGamma safeAlpha safeP 0 1 safeCounts
    safeProb_nonneg safeProb_sum (by norm_num) (by norm_num) safeGood_highprob
    hβ hβpos hρ (by norm_num [safeGamma]) (by norm_num [safeGamma])
    (by norm_num [safeAlpha, safeA, safeP]) (le_of_lt safeP_pos) (by norm_num) (by norm_num)
    hrew (fun ω hω => safeMhatOf_empirical ω hω)
    (fun ω hω => safeMhatOf_reward_concentration ω hω)
    (fun ω hω => safeMhatOf_transition_concentration ω hω)
    (fun ω hω => safeMhatOf_maximizes ω hω)
  have hgood : safeGood (false, false) := ⟨rfl, rfl⟩
  have hg := hresult (false, false) hgood
  unfold Zeta at hg
  rw [safeMhatOf_good (false, false) hgood] at hg
  rw [safe_return_piStar_m, safe_return_beta_m, safe_return_piStar_mhat,
    safe_return_beta_mhat, safe_samplingTerm] at hg
  have hsqrt_sq : (2 / 3 : ℝ) < (1 : ℝ) ^ 2 := by norm_num
  have hsqrt : Real.sqrt (2 / 3) < (1 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 hsqrt_sq
  norm_num [safeGamma, safeAlpha, safeA, safeP] at hg
  have hsqrt' : Real.sqrt 2 / Real.sqrt 3 < (1 : ℝ) := by
    simpa [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) 3] using hsqrt
  nlinarith [safeP_pos, hsqrt']

def claim_5 : Prop := claim_2

theorem prove_claim_5 : claim_5 := prove_claim_2

def claim_8 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [Nonempty S] [Nonempty A]
    (M Mhat : MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ)
    (γ Cr CT Rmax : ℝ) (counts : S → A → ℕ),
    IsPolicyFamily π → IsPolicyFamily β → (∀ s a, 0 < β s a) → IsStateDist ρ →
    0 < γ → γ < 1 → 0 ≤ Cr → 0 ≤ CT → 0 ≤ Rmax →
    (∀ s a, |M.reward s a| ≤ Rmax) →
    IsEmpiricalMDP Mhat counts →
    (∀ s a, |Mhat.reward s a - M.reward s a| ≤ Cr / Real.sqrt (counts s a : ℝ)) →
    (∀ s a, (∑ s', |Mhat.trans s a s' - M.trans s a s'|) ≤
      CT / Real.sqrt (counts s a : ℝ)) →
    |DiscountedReturn Mhat π ρ γ - DiscountedReturn M π ρ γ| ≤
      SamplingTerm M Mhat π β ρ γ Cr CT Rmax counts

end Audit.A3730
