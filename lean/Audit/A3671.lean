import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3671

/-- Helper: a finite product of nonnegative reals is monotone in each factor. -/
theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have hfa : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have h1a : f a ≤ g a := h1 a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa h1a
    have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1s : ∀ i ∈ s, f i ≤ g i := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0s
    calc f a * ∏ i ∈ s, f i ≤ g a * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right h1a hps
      _ ≤ g a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left (ih h0s h1s) hga

/-- Helper: Bernoulli-type bound (1 - u)^n ≥ 1 - n*u` for `0 ≤ u ≤ 1`. -/
theorem one_sub_pow_ge : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → u ≤ 1 → 1 - (n : ℝ) * u ≤ (1 - u) ^ n
  | 0, u, _, _ => by simp
  | n + 1, u, hu0, hu1 => by
    have ih := one_sub_pow_ge n u hu0 hu1
    have hmul : (1 - (n : ℝ) * u) * (1 - u) ≤ (1 - u) ^ n * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hkey : (1 - (n : ℝ) * u) * (1 - u) = 1 - ((n + 1 : ℕ) : ℝ) * u + (n : ℝ) * u ^ 2 := by
      push_cast
      ring
    have hnn : 0 ≤ (n : ℝ) * u ^ 2 := by positivity
    have hstep : 1 - ((n + 1 : ℕ) : ℝ) * u ≤ (1 - u) ^ n * (1 - u) := by linarith
    have hpow : (1 - u) ^ n * (1 - u) = (1 - u) ^ (n + 1) := by ring
    linarith

/-- Pointwise inequality behind (18): `|cos θ| ≤ (15/16 + cos 2θ / 16)^4`. -/
theorem abs_cos_le_fourth : ∀ θ : ℝ, |Real.cos θ| ≤ ((15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * θ)) ^ 4 := by
  intro θ
  set c : ℝ := Real.cos θ
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hc1 : c ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  have hrew : (15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * θ) = (7 + c ^ 2) / 8 := by
    have h2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := Real.cos_two_mul θ
    rw [h2]
    ring
  rw [hrew]
  have hu0 : 0 ≤ (1 - c ^ 2) / 8 := by linarith
  have hu1 : (1 - c ^ 2) / 8 ≤ 1 := by linarith
  have hb := one_sub_pow_ge 8 ((1 - c ^ 2) / 8) hu0 hu1
  have h8 : 1 - ((8 : ℕ) : ℝ) * ((1 - c ^ 2) / 8) = c ^ 2 := by
    push_cast
    ring
  have hbase : (7 + c ^ 2) / 8 = 1 - (1 - c ^ 2) / 8 := by ring
  have hsq : c ^ 2 ≤ ((7 + c ^ 2) / 8) ^ 8 := by
    rw [h8] at hb
    rw [hbase]
    exact hb
  have hpow8 : ((7 + c ^ 2) / 8) ^ 8 = (((7 + c ^ 2) / 8) ^ 4) ^ 2 := by ring
  rw [hpow8] at hsq
  have hnn : 0 ≤ ((7 + c ^ 2) / 8) ^ 4 := by positivity
  have habs : |c| ≤ |((7 + c ^ 2) / 8) ^ 4| := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hnn] at habs

/-- Pointwise inequality behind (19): `|cos θ| |cos θ'| ≤ (15/16 + cos 2(θ+θ') / 16)^2`. -/
theorem abs_cos_mul_le_sq : ∀ θ θ' : ℝ,
    |Real.cos θ| * |Real.cos θ'| ≤ ((15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * (θ + θ'))) ^ 2 := by
  intro θ θ'
  set a : ℝ := Real.cos (θ + θ')
  set b : ℝ := Real.cos (θ - θ')
  have hb1 : |b| ≤ 1 := Real.abs_cos_le_one (θ - θ')
  have ha1 : |a| ≤ 1 := Real.abs_cos_le_one (θ + θ')
  have hprod : Real.cos θ * Real.cos θ' = (a + b) / 2 := by
    have h1 : Real.cos (θ + θ') = Real.cos θ * Real.cos θ' - Real.sin θ * Real.sin θ' := Real.cos_add θ θ'
    have h2 : Real.cos (θ - θ') = Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' := Real.cos_sub θ θ'
    linarith
  have habs : |Real.cos θ * Real.cos θ'| ≤ (|a| + 1) / 2 := by
    rw [hprod, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri : |a + b| ≤ |a| + |b| := abs_add_le a b
    linarith
  rw [abs_mul] at habs
  set t : ℝ := |a|
  have ht0 : 0 ≤ t := abs_nonneg a
  have ht1 : t ≤ 1 := ha1
  have hkey : (7 + t ^ 2) ^ 2 - 32 * (1 + t) = (1 - t) ^ 2 * (t ^ 2 + 2 * t + 17) := by ring
  have hpos : 0 ≤ (1 - t) ^ 2 * (t ^ 2 + 2 * t + 17) :=
    mul_nonneg (sq_nonneg _) (by linarith [sq_nonneg t])
  have h32 : 32 * (1 + t) ≤ (7 + t ^ 2) ^ 2 := by linarith
  have hrew : (15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * (θ + θ')) = (7 + a ^ 2) / 8 := by
    have h2 : Real.cos (2 * (θ + θ')) = 2 * a ^ 2 - 1 := Real.cos_two_mul (θ + θ')
    rw [h2]
    ring
  have ht2 : t ^ 2 = a ^ 2 := by
    simp [t, sq_abs]
  have hmain : (1 + t) / 2 ≤ ((7 + a ^ 2) / 8) ^ 2 := by
    rw [← ht2]
    have hdiv : ((7 + t ^ 2) / 8) ^ 2 = (7 + t ^ 2) ^ 2 / 64 := by ring
    rw [hdiv]
    linarith
  rw [hrew]
  linarith

/-- Lemma 7.1, estimate (18): with
`F(ξ) = ∏_j |cos(π ξ v_j)|` and `G(ξ) = ∏_j (15/16 + cos(2π ξ v_j)/16)`,
for every `ξ ∈ [0,1]` we have `F(ξ) ≤ G(ξ)^4`. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℤ) (ξ : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 →
    (∏ j : Fin n, |Real.cos (Real.pi * ξ * (v j : ℝ))|) ≤
      (∏ j : Fin n, ((15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * Real.pi * ξ * (v j : ℝ)))) ^ 4

/-- Lemma 7.1, estimate (19): for every `ξ, ξ' ∈ [0,1]`,
`F(ξ) F(ξ') ≤ G(ξ + ξ')^2` (the sum `ξ + ξ'` is taken modulo 1, which is
automatic here since the `v_j` are integers). -/
def claim_2 : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℤ) (ξ ξ' : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → ξ' ∈ Set.Icc (0 : ℝ) 1 →
    (∏ j : Fin n, |Real.cos (Real.pi * ξ * (v j : ℝ))|) *
      (∏ j : Fin n, |Real.cos (Real.pi * ξ' * (v j : ℝ))|) ≤
      (∏ j : Fin n, ((15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * Real.pi * (ξ + ξ') * (v j : ℝ)))) ^ 2

theorem prove_claim_1 : claim_1 := by
  intro n v ξ _
  have hp : ∀ j : Fin n, |Real.cos (Real.pi * ξ * (v j : ℝ))| ≤
      ((15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * Real.pi * ξ * (v j : ℝ))) ^ 4 := by
    intro j
    have h := abs_cos_le_fourth (Real.pi * ξ * (v j : ℝ))
    have h2 : 2 * (Real.pi * ξ * (v j : ℝ)) = 2 * Real.pi * ξ * (v j : ℝ) := by ring
    rwa [h2] at h
  calc (∏ j : Fin n, |Real.cos (Real.pi * ξ * (v j : ℝ))|)
      ≤ ∏ j : Fin n, ((15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * Real.pi * ξ * (v j : ℝ))) ^ 4 :=
        prod_le_prod_nonneg Finset.univ _ _ (fun j _ => abs_nonneg _) (fun j _ => hp j)
    _ = (∏ j : Fin n, ((15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * Real.pi * ξ * (v j : ℝ)))) ^ 4 := by
        rw [← Finset.prod_pow]

theorem prove_claim_2 : claim_2 := by
  intro n v ξ ξ' _ _
  have hp : ∀ j : Fin n,
      |Real.cos (Real.pi * ξ * (v j : ℝ))| * |Real.cos (Real.pi * ξ' * (v j : ℝ))| ≤
      ((15 : ℝ) / 16 + (1 : ℝ) / 16 * Real.cos (2 * Real.pi * (ξ + ξ') * (v j : ℝ))) ^ 2 := by
    intro j
    have h := abs_cos_mul_le_sq (Real.pi * ξ * (v j : ℝ)) (Real.pi * ξ' * (v j : ℝ))
    have h2 : 2 * (Real.pi * ξ * (v j : ℝ) + Real.pi * ξ' * (v j : ℝ)) =
        2 * Real.pi * (ξ + ξ') * (v j : ℝ) := by ring
    rwa [h2] at h
  calc (∏ j : Fin n, |Real.cos (Real.pi * ξ * (v j : ℝ))|) *
        (∏ j : Fin n, |Real.cos (Real.pi * ξ' * (v j : ℝ))|)
      = ∏ j : Fin n, (|Real.cos (Real.pi * ξ * (v j : ℝ))| * |Real.cos (Real.pi * ξ' * (v j : ℝ))|) := by
        rw [← Finset.prod_mul_distrib]
    _ ≤ ∏ j : Fin n, ((15 : ℝ) / 16 + (1 : ℝ) / 16 *
          Real.cos (2 * Real.pi * (ξ + ξ') * (v j : ℝ))) ^ 2 :=
        prod_le_prod_nonneg Finset.univ _ _ (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (fun j _ => hp j)
    _ = (∏ j : Fin n, ((15 : ℝ) / 16 + (1 : ℝ) / 16 *
          Real.cos (2 * Real.pi * (ξ + ξ') * (v j : ℝ)))) ^ 2 := by
        rw [← Finset.prod_pow]

def signEntry (b : Bool) : ℝ := if b then 1 else -1

def signMatrix {n : ℕ} (b : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => signEntry (b i j)

theorem signEntry_sq (b : Bool) : signEntry b ^ 2 = 1 := by cases b <;> norm_num [signEntry]

theorem signEntry_not (b : Bool) : signEntry (!b) = - signEntry b := by cases b <;> norm_num [signEntry]

/-- Flip the sign at the entry (p, q). -/
def flipAt {n : ℕ} (p q : Fin n) (b : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i j => if i = p then (if j = q then !(b p q) else b p j) else b i j

theorem flipAt_involutive {n : ℕ} (p q : Fin n) : Function.Involutive (flipAt p q) := by
  intro b
  funext i j
  simp only [flipAt]
  by_cases hi : i = p
  · subst hi
    by_cases hj : j = q
    · subst hj
      simp
    · simp [hj]
  · simp [hi]

theorem sum_sign_prod {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (∑ b : Fin n → Fin n → Bool, ∏ i : Fin n, signEntry (b (σ i) i) * signEntry (b (τ i) i)) =
      if σ = τ then (2 : ℝ) ^ (n ^ 2) else 0 := by
  by_cases h : σ = τ
  · subst h
    simp only [↓reduceIte]
    have h1 : ∀ b : Fin n → Fin n → Bool,
        (∏ i : Fin n, signEntry (b (σ i) i) * signEntry (b (σ i) i)) = 1 := by
      intro b
      have hsq : (∏ i : Fin n, signEntry (b (σ i) i) * signEntry (b (σ i) i)) =
          ∏ i : Fin n, signEntry (b (σ i) i) ^ 2 := by
        simp_rw [sq]
      rw [hsq]
      simp_rw [signEntry_sq]
      simp
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, ← sq]
    push_cast
    rfl
  · simp only [h, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ : ∃ i, σ i ≠ τ i := by
      by_contra hall
      have hall' : ∀ i, σ i = τ i := fun i => by by_contra hne; exact hall ⟨i, hne⟩
      exact h (Equiv.ext hall')
    let e : (Fin n → Fin n → Bool) ≃ (Fin n → Fin n → Bool) :=
      { toFun := flipAt (σ i₀) i₀, invFun := flipAt (σ i₀) i₀,
        left_inv := flipAt_involutive (σ i₀) i₀, right_inv := flipAt_involutive (σ i₀) i₀ }
    let g : (Fin n → Fin n → Bool) → Fin n → ℝ := fun b i =>
      signEntry (b (σ i) i) * signEntry (b (τ i) i)
    have he : ∀ b, e b = flipAt (σ i₀) i₀ b := fun _ => rfl
    have hflip : ∀ b, (∏ i : Fin n, g (e b) i) = - ∏ i : Fin n, g b i := by
      intro b
      have hmem : i₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i₀
      have hkey : ∏ i : Fin n, g (e b) i = g (e b) i₀ * ∏ i ∈ Finset.univ.erase i₀, g (e b) i :=
        (Finset.mul_prod_erase Finset.univ (g (e b)) hmem).symm
      have herase : ∏ i ∈ Finset.univ.erase i₀, g (e b) i = ∏ i ∈ Finset.univ.erase i₀, g b i := by
        refine Finset.prod_congr rfl ?_
        intro i hi
        have hi' : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hσne : σ i ≠ σ i₀ := fun h' => hi' (σ.injective h')
        rw [he]
        simp only [g, flipAt, hσne, ↓reduceIte]
        by_cases hτ : τ i = σ i₀
        · simp [hτ, hi']
        · simp [hτ]
      have h0 : g (e b) i₀ = - g b i₀ := by
        have hi₀' : τ i₀ ≠ σ i₀ := hi₀.symm
        rw [he]
        simp only [g, flipAt, hi₀', ↓reduceIte, signEntry_not]
        ring
      have hkey2 : ∏ i : Fin n, g b i = g b i₀ * ∏ i ∈ Finset.univ.erase i₀, g b i :=
        (Finset.mul_prod_erase Finset.univ (g b) hmem).symm
      rw [hkey, herase, h0, hkey2]
      ring
    have hsum : (∑ b, ∏ i : Fin n, g b i) = ∑ b, ∏ i : Fin n, g (e b) i :=
      (Equiv.sum_comp e (fun b => ∏ i : Fin n, g b i)).symm
    simp_rw [hflip, Finset.sum_neg_distrib] at hsum
    linarith

/-- Equation (1) of the paper: for a uniformly random `n × n` matrix `M_n` with entries `±1`,
`E((det M_n)^2) = n!`, written as the sum over all `2^(n^2)` sign matrices. -/
def claim_3 : Prop :=
  ∀ n : ℕ, (∑ b : Fin n → Fin n → Bool, (Matrix.det (signMatrix b)) ^ 2) =
    (n.factorial : ℝ) * (2 : ℝ) ^ (n ^ 2)

theorem prove_claim_3 : claim_3 := by
  intro n
  have hdet : ∀ b : Fin n → Fin n → Bool, Matrix.det (signMatrix b) =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, signEntry (b (σ i) i) := by
    intro b
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, signMatrix]
  have hsq : ∀ b : Fin n → Fin n → Bool, (Matrix.det (signMatrix b)) ^ 2 =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ i : Fin n, signEntry (b (σ i) i) * signEntry (b (τ i) i) := by
    intro b
    rw [hdet b, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hσ : ∀ σ : Equiv.Perm (Fin n),
      (∑ b : Fin n → Fin n → Bool, ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ i : Fin n, signEntry (b (σ i) i) * signEntry (b (τ i) i)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 * (2 : ℝ) ^ (n ^ 2) := by
    intro σ
    rw [Finset.sum_comm]
    have h1 : (∑ τ : Equiv.Perm (Fin n), ∑ b : Fin n → Fin n → Bool,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ i : Fin n, signEntry (b (σ i) i) * signEntry (b (τ i) i)) =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          (∑ b : Fin n → Fin n → Bool, ∏ i : Fin n, signEntry (b (σ i) i) * signEntry (b (τ i) i)) := by
      calc (∑ τ : Equiv.Perm (Fin n), ∑ b : Fin n → Fin n → Bool,
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
              ∏ i : Fin n, signEntry (b (σ i) i) * signEntry (b (τ i) i))
          = ∑ τ : Equiv.Perm (Fin n), ∑ b : Fin n → Fin n → Bool,
              ((Equiv.Perm.sign σ : ℤ) : ℝ) * (((Equiv.Perm.sign τ : ℤ) : ℝ) *
                ∏ i : Fin n, signEntry (b (σ i) i) * signEntry (b (τ i) i)) := by
            refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * (((Equiv.Perm.sign τ : ℤ) : ℝ) *
              (∑ b : Fin n → Fin n → Bool, ∏ i : Fin n, signEntry (b (σ i) i) * signEntry (b (τ i) i))) := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            simp_rw [← Finset.mul_sum]
        _ = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
              (∑ b : Fin n → Fin n → Bool, ∏ i : Fin n, signEntry (b (σ i) i) * signEntry (b (τ i) i)) := by
            simp_rw [← Finset.mul_sum]
    rw [h1]
    simp_rw [sum_sign_prod]
    have h2 : (∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        (if σ = τ then (2 : ℝ) ^ (n ^ 2) else 0)) =
        ∑ τ : Equiv.Perm (Fin n), if σ = τ then ((Equiv.Perm.sign τ : ℤ) : ℝ) * (2 : ℝ) ^ (n ^ 2) else 0 := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs <;> ring
    rw [h2, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hσ]
  have hsign : ∀ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp_rw [hsign, one_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
  

def signVec {n : ℕ} (b : Fin n → Bool) : Fin n → ℝ := fun i => signEntry (b i)

theorem signEntry_injective : ∀ a b : Bool, signEntry a = signEntry b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp [signEntry] at h ⊢ <;> norm_num at h

open Classical in
/-- Lemma 2.1 (Odlyzko). -/
def claim_4 : Prop :=
  ∀ (n d : ℕ) (W : Submodule ℝ (Fin n → ℝ)), d < n → Module.finrank ℝ W = d →
    (Finset.univ.filter (fun b : Fin n → Bool => signVec b ∈ W)).card ≤ 2 ^ d

theorem prove_claim_4 : claim_4 := by
  intro n d W hdn hfin
  classical
  let c : Fin n → Module.Dual ℝ W := fun i => (LinearMap.proj i).comp W.subtype
  have hspan : Submodule.span ℝ (Set.range c) = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    obtain ⟨ψ, rfl⟩ := LinearMap.dualMap_surjective_of_injective W.subtype_injective φ
    have hψ : ψ = ∑ i : Fin n, ψ (Pi.single i (1 : ℝ)) •
        (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) := by
      apply LinearMap.ext
      intro x
      have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply, Finset.sum_apply]
      calc ψ x = ψ (∑ i : Fin n, x i • Pi.single i (1 : ℝ)) := by rw [← hx]
        _ = ∑ i : Fin n, x i * ψ (Pi.single i (1 : ℝ)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_eq_mul]
        _ = ∑ i : Fin n, ψ (Pi.single i (1 : ℝ)) * ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) x) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [LinearMap.proj_apply]
            ring
        _ = (∑ i : Fin n, ψ (Pi.single i (1 : ℝ)) •
              (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)) x := by
            simp [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hψ, map_sum]
    have hmem : ∀ i : Fin n, W.subtype.dualMap (ψ (Pi.single i (1 : ℝ)) •
        (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)) = ψ (Pi.single i (1 : ℝ)) • c i := by
      intro i
      apply LinearMap.ext
      intro w
      simp [c, LinearMap.dualMap_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    simp_rw [hmem]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (Set.range c)
  have ht_span' : Submodule.span ℝ t = ⊤ := ht_span.trans hspan
  have ht_fin : t.Finite := Set.finite_coe_iff.mp ht_li.finite
  let _ : Fintype t := ht_fin.fintype
  let B : Module.Basis t ℝ (Module.Dual ℝ W) := Module.Basis.mk ht_li (by
    rw [Subtype.range_coe, ht_span'])
  have hcard_t : Fintype.card t = d := by
    rw [← Module.finrank_eq_card_basis B, Subspace.dual_finrank_eq, hfin]
  have hmem : ∀ x : t, ∃ i : Fin n, c i = (x : Module.Dual ℝ W) := fun x => ht_sub x.2
  let idx : t → Fin n := fun x => Classical.choose (hmem x)
  have hidx : ∀ x : t, c (idx x) = (x : Module.Dual ℝ W) := fun x => Classical.choose_spec (hmem x)
  have hidx_inj : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    rw [← hidx x, ← hidx y, hxy]
  let S : Finset (Fin n) := Finset.univ.image idx
  have hS_card : S.card = d := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hcard_t]
  have hker : ∀ w : W, (∀ i ∈ S, w.1 i = 0) → w = 0 := by
    intro w hS
    have hall : ∀ x : t, (x : Module.Dual ℝ W) w = 0 := by
      intro x
      have hx : (x : Module.Dual ℝ W) = c (idx x) := (hidx x).symm
      rw [hx]
      simp only [c, LinearMap.comp_apply, LinearMap.proj_apply]
      exact hS (idx x) (Finset.mem_image_of_mem idx (Finset.mem_univ x))
    have hφ : ∀ φ : Module.Dual ℝ W, φ w = 0 := by
      intro φ
      have hrepr : φ ∈ Submodule.span ℝ t := by
        rw [ht_span']
        trivial
      induction hrepr using Submodule.span_induction with
      | mem φ hφ => exact hall ⟨φ, hφ⟩
      | zero => simp
      | add a b _ _ ha hb => simp [map_add, ha, hb]
      | smul r a _ ha => simp [map_smul, ha]
    apply Subtype.ext
    ext i
    have hi := hφ (c i)
    simp only [c, LinearMap.comp_apply, LinearMap.proj_apply] at hi
    exact hi
  let F : Finset (Fin n → Bool) := Finset.univ.filter (fun b => signVec b ∈ W)
  have hinj : ∀ b₁ ∈ F, ∀ b₂ ∈ F, (fun i : S => b₁ i) = (fun i : S => b₂ i) → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ hEq
    have hmem₁ : signVec b₁ ∈ W := (Finset.mem_filter.mp hb₁).2
    have hmem₂ : signVec b₂ ∈ W := (Finset.mem_filter.mp hb₂).2
    have hw : (⟨signVec b₁ - signVec b₂, W.sub_mem hmem₁ hmem₂⟩ : W) = 0 := by
      refine hker _ fun i hi => ?_
      have h := congrFun hEq ⟨i, hi⟩
      simp only [signVec, Pi.sub_apply, Pi.zero_apply]
      rw [h, sub_self]
    have hsv : signVec b₁ = signVec b₂ := by
      have h : signVec b₁ - signVec b₂ = 0 := by simpa using congrArg Subtype.val hw
      exact sub_eq_zero.mp h
    ext i
    have hi := congrFun hsv i
    simp only [signVec, signEntry] at hi
    exact signEntry_injective (b₁ i) (b₂ i) hi
  calc F.card ≤ (Finset.univ : Finset (S → Bool)).card := by
        refine Finset.card_le_card_of_injOn (fun b (i : S) => b i) (fun b _ => Finset.mem_univ _) ?_
        intro b₁ hb₁ b₂ hb₂ hEq
        exact hinj b₁ hb₁ b₂ hb₂ hEq
    _ = 2 ^ S.card := by
        simp [Fintype.card_fun, Fintype.card_bool]
    _ = 2 ^ d := by rw [hS_card]

end Audit.A3671
