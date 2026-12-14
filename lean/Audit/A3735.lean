import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3735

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

def PolicyKernelMatrix {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDPStruct S A) (π : S → A → ℝ) : Matrix S S ℝ :=
  fun s s' => ∑ a, π s a * M.trans s a s'

noncomputable def MatrixDistAt {S : Type} [Fintype S] [DecidableEq S]
    (K : Matrix S S ℝ) (d0 : S → ℝ) (n : ℕ) : S → ℝ := d0 ᵥ* K ^ n

noncomputable def MatrixDiscountedReturn {S : Type} [Fintype S] [DecidableEq S]
    (γ : ℝ) (K : Matrix S S ℝ) (d0 r : S → ℝ) : ℝ :=
  ∑' n : ℕ, γ ^ n * ∑ s, MatrixDistAt K d0 n s * r s

noncomputable def MatrixOccupancy {S : Type} [Fintype S] [DecidableEq S]
    (γ : ℝ) (K : Matrix S S ℝ) (d0 : S → ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * MatrixDistAt K d0 n s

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

def claim_2 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [Nonempty S] [Nonempty A]
    (M : MDPStruct S A) (β πstar : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ),
    IsPolicyFamily β → (∀ s a, 0 < β s a) →
    (∀ s, 0 ≤ ρ s) → (∑ s, ρ s = 1) → 0 < γ → γ < 1 →
    (Maximizes (CQLValueObjective M · β ρ γ α) πstar ↔
      Maximizes (CQLPenalizedObjectiveMatrix M · β ρ γ α) πstar)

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

noncomputable def TrueIterSeq {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : ℕ → S → A → ℝ) (γ : ℝ) (q0 : S → A → ℝ) :
    ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => Bellman M (π n) γ (TrueIterSeq M π γ q0 n)

noncomputable def CQLIter {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : ℕ → S → A → ℝ) (β : S → A → ℝ)
    (μ : ℕ → S → A → ℝ)
    (γ : ℝ) (α : ℕ → ℝ) (q0 : S → A → ℝ) : ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => fun s a => Bellman M (π n) γ (CQLIter M π β μ γ α q0 n) s a -
      α (n + 1) * ((μ n s a - β s a) / β s a)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : MDPStruct S A) (π : ℕ → S → A → ℝ) (β : S → A → ℝ)
    (μ : ℕ → S → A → ℝ) (q0 : S → A → ℝ)
    (γ : ℝ) (k : ℕ),
    (∀ n, IsPolicyFamily (π n)) → IsPolicyFamily β →
    (∀ s a, 0 < β s a) → (∀ n, IsPolicyFamily (μ n)) →
    0 < γ → γ < 1 → 0 < k →
    ∀ past : ℕ → ℝ, ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α →
      let αseq := Function.update past k α
      ∀ s,
      PolicyExp (β s) (CQLIter M π β μ γ αseq q0 k s) -
          PolicyExp (μ k s) (CQLIter M π β μ γ αseq q0 k s) >
        PolicyExp (β s) (TrueIterSeq M π γ q0 k s) -
          PolicyExp (μ k s) (TrueIterSeq M π γ q0 k s)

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
    (F : Matrix ι κ ℝ) (D : Matrix ι ι ℝ) (β π target weight : ι → ℝ) (α : ℝ),
    (∀ i j, i ≠ j → D i j = 0) → (∀ i, 0 < D i i) →
    IsPolicy β → (∀ a, 0 < β a) → IsPolicy π → IsPolicy weight →
    IsUnit (F.transpose * D * F) →
    (∀ a, α ≥ D1Threshold F D π β target a) →
    (∑ a, weight a * D1Qhat F D π β target α a) ≤ ∑ a, weight a * target a

abbrev D1Act := Fin 2

noncomputable def d1beta : D1Act → ℝ := ![1 / 2, 1 / 2]

noncomputable def d1pi : D1Act → ℝ := ![3 / 4, 1 / 4]

noncomputable def d1F : Matrix D1Act (Fin 1) ℝ := !![1; 2]

noncomputable def d1D : Matrix D1Act D1Act ℝ := !![1 / 2, 0; 0, 1 / 2]

noncomputable def d1gram : Matrix (Fin 1) (Fin 1) ℝ := d1F.transpose * d1D * d1F

noncomputable def d1gramInv : Matrix (Fin 1) (Fin 1) ℝ := !![2 / 5]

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

noncomputable def safeF (x : ℝ) : ℝ :=
  (2 * safeA * x - 2 * safeAlpha * (16 * x ^ 2 / 3 - 8 * x + 3)) / (2 - x)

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
    (M : MDPStruct S A) (Mhat : Ω → MDPStruct S A) (β : S → A → ℝ)
    (πstar : Ω → S → A → ℝ)
    (ρ : S → ℝ) (γ α Cr CT Rmax : ℝ) (counts : Ω → S → A → ℕ),
    (∀ ω, 0 ≤ prob ω) → (∑ ω, prob ω = 1) → 0 < δ → δ < 1 →
    1 - δ ≤ EventProb prob Good →
    IsPolicyFamily β → (∀ s a, 0 < β s a) → IsStateDist ρ →
    0 < γ → γ < 1 → 0 < α → 0 ≤ Cr → 0 ≤ CT → 0 ≤ Rmax →
    (∀ s a, |M.reward s a| ≤ Rmax) →
    (∀ ω, Good ω → IsEmpiricalMDP (Mhat ω) (counts ω)) →
    (∀ ω, Good ω → ∀ s a, |(Mhat ω).reward s a - M.reward s a| ≤
      Cr / Real.sqrt (counts ω s a : ℝ)) →
    (∀ ω, Good ω → ∀ s a, (∑ s', |(Mhat ω).trans s a s' - M.trans s a s'|) ≤
      CT / Real.sqrt (counts ω s a : ℝ)) →
    (∀ ω, Good ω → Maximizes (CQLPenalizedObjective (Mhat ω) · β ρ γ α) (πstar ω)) →
    ∀ ω, Good ω →
      (α / (1 - γ) * ∑ s, DiscountedOccupancy (Mhat ω) (πstar ω) ρ γ s *
          CQLStatePenaltySelf (πstar ω) β s ≤
        DiscountedReturn (Mhat ω) (πstar ω) ρ γ -
          DiscountedReturn (Mhat ω) β ρ γ) ∧
      (DiscountedReturn M (πstar ω) ρ γ ≥ DiscountedReturn M β ρ γ -
        Zeta M Mhat (πstar ω) β ρ γ Cr CT Rmax (counts ω) ω)

noncomputable def safeProb (ω : Bool × Bool) : ℝ :=
  (if ω.1 then safeP else 1 - safeP) * (if ω.2 then safeP else 1 - safeP)

def safeGood (ω : Bool × Bool) : Prop := ω.1 = false ∧ ω.2 = false

noncomputable def safeMhatOf (ω : Bool × Bool) : MDPStruct Bool Bool where
  reward s a := if s = false then (if a = false then safeA else 0)
    else if a = false then (if ω.1 then safeP else 0) else (if ω.2 then safeP else 0)
  trans := safeM.trans
  trans_nonneg := safeM.trans_nonneg
  trans_sum := safeM.trans_sum

def claim_5 : Prop := claim_2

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

end Audit.A3735
