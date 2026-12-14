import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3702

open Set

-- ===== beta =====
def beta (R T t : ℝ) : ℝ := max 0 (R * (t - T))
lemma beta_nonneg (R T t : ℝ) : 0 ≤ beta R T t := by unfold beta; exact le_max_left _ _
lemma beta_mono_t (R T : ℝ) (hR : 0 < R) : Monotone (beta R T) := by
  intro a b hab; unfold beta
  exact max_le_max (le_refl 0) (mul_le_mul_of_nonneg_left (sub_le_sub_right hab T) (le_of_lt hR))
lemma beta_inv {R T x y : ℝ} (hR : 0 < R) (h : beta R T x ≤ y) : x ≤ y / R + T := by
  unfold beta at h
  have hle : R * (x - T) ≤ y := le_trans (le_max_right _ _) h
  have hle' : x - T ≤ y / R := by rw [le_div_iff₀ hR]; simpa [mul_comm] using hle
  linarith

-- ===== rightLim and supNonneg =====
noncomputable def rightLim (f : ℝ → ℝ) (t : ℝ) : ℝ := sInf (f '' Ioi t)
noncomputable def supNonneg (g : ℝ → ℝ) : EReal := ⨆ t : {t : ℝ // 0 ≤ t}, (g t : EReal)

lemma rightLim_mem_bound (f : ℝ → ℝ) (t : ℝ) : f (t+1) ∈ f '' Ioi t := by exact ⟨t+1, lt_add_one t, rfl⟩
lemma rightLim_bddBelow (f : ℝ → ℝ) (hf : Monotone f) (t : ℝ) : BddBelow (f '' Ioi t) := by
  refine ⟨f t, ?_⟩; intro y hy; rcases hy with ⟨s, hs, rfl⟩; exact hf (le_of_lt hs)
lemma le_rightLim (f : ℝ → ℝ) (hf : Monotone f) (t : ℝ) : f t ≤ rightLim f t := by
  unfold rightLim; apply le_csInf
  · exact ⟨f (t+1), rightLim_mem_bound f t⟩
  · intro y hy; rcases hy with ⟨s, hs, rfl⟩; exact hf (le_of_lt hs)
lemma rightLim_le_shift (f : ℝ → ℝ) (hf : Monotone f) (t eps : ℝ) (heps : 0 < eps) : rightLim f t ≤ f (t + eps) := by
  unfold rightLim; apply csInf_le
  · exact rightLim_bddBelow f hf t
  · exact ⟨t+eps, lt_add_of_pos_right t heps, rfl⟩
lemma coe_sup_le (g h : ℝ → ℝ) (hgh : ∀ t, 0 ≤ t → g t ≤ h t) : supNonneg g ≤ supNonneg h := by
  unfold supNonneg; apply iSup_le; intro t
  have hc : ((g (t:ℝ) : ℝ) : EReal) ≤ ((h (t:ℝ) : ℝ) : EReal) := by exact_mod_cast hgh t t.property
  exact le_trans hc (le_iSup_of_le t (by rfl))
lemma le_supNonneg (g : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) : (g t : EReal) ≤ supNonneg g := by
  unfold supNonneg; exact le_iSup_of_le ⟨t, ht⟩ (by rfl)
lemma ereallim_finite (k : ℝ) {x : EReal} (hxbot : x ≠ ⊥)
    (h : ∀ eps : ℝ, 0 < eps → x ≤ (k : EReal) + (eps : EReal)) : x ≤ (k : EReal) := by
  refine EReal.rec (motive := fun x : EReal => x ≠ ⊥ →
      (∀ eps : ℝ, 0 < eps → x ≤ (k : EReal) + (eps : EReal)) → x ≤ (k : EReal)) ?_ ?_ ?_ x hxbot h
  · intro hx _; exact (hx rfl).elim
  · intro xr _ h; rw [EReal.coe_le_coe_iff]; apply le_of_forall_pos_le_add
    intro eps heps; have hh := h eps heps; rw [← EReal.coe_add] at hh; exact EReal.coe_le_coe_iff.mp hh
  · intro _ h; have hh := h 1 (by norm_num); rw [← EReal.coe_add] at hh
    exact False.elim ((not_le_of_gt (EReal.coe_lt_top (k + 1))) hh)
lemma ereallim_aux {x K : EReal} (hxbot : x ≠ ⊥) (hKbot : K ≠ ⊥)
    (h : ∀ eps : ℝ, 0 < eps → x ≤ K + (eps : EReal)) : x ≤ K := by
  refine EReal.rec (motive := fun K => x ≠ ⊥ → K ≠ ⊥ →
      (∀ eps : ℝ, 0 < eps → x ≤ K + (eps : EReal)) → x ≤ K) ?_ ?_ ?_ K hxbot hKbot h
  · intro _ hKb _; exact (hKb rfl).elim
  · intro k _ hKbot' h; exact ereallim_finite k hxbot h
  · intro _ _ _; simp
lemma claim2_proof (f : ℝ → ℝ) (hf : Monotone f) (R : ℝ) (hR : 0 < R) :
    supNonneg (fun t => rightLim f t - R * t) = supNonneg (fun t => f t - R * t) := by
  apply le_antisymm
  · unfold supNonneg; apply iSup_le; intro t
    have hKbot : (⨆ u : {u : ℝ // 0 ≤ u}, ((f u - R * u : ℝ) : EReal)) ≠ ⊥ := by
      intro hb
      have hbnd : ((f 0 - R * 0 : ℝ) : EReal) ≤ (⨆ u : {u : ℝ // 0 ≤ u}, ((f u - R * u : ℝ) : EReal)) :=
        le_iSup_of_le ⟨0, le_rfl⟩ (by rfl)
      rw [hb] at hbnd
      exact (not_le_of_gt (by norm_num : (⊥ : EReal) < ((f 0 - R * 0 : ℝ) : EReal))) hbnd
    apply ereallim_aux (EReal.coe_ne_bot _) hKbot
    intro eta heta
    let eps : ℝ := eta / R
    have heps : 0 < eps := div_pos heta hR
    have hRep : R * eps = eta := by dsimp [eps]; field_simp [ne_of_gt hR]
    have hshift : rightLim f (t:ℝ) ≤ f ((t:ℝ) + eps) := rightLim_le_shift f hf (t:ℝ) eps heps
    have hpoint : ((rightLim f (t:ℝ) - R * (t:ℝ) : ℝ) : EReal) ≤
        ((f ((t:ℝ)+eps) - R * ((t:ℝ)+eps) : ℝ) : EReal) + (eta : EReal) := by
      rw [← EReal.coe_add]; rw [EReal.coe_le_coe_iff]; linarith
    have hsup : ((f ((t:ℝ)+eps) - R * ((t:ℝ)+eps) : ℝ) : EReal) ≤
        (⨆ u : {u : ℝ // 0 ≤ u}, ((f u - R * u : ℝ) : EReal)) := by
      exact le_iSup_of_le ⟨(t:ℝ)+eps, by linarith [t.property]⟩ (by rfl)
    exact le_trans hpoint (add_le_add hsup (le_refl (eta : EReal)))
  · apply coe_sup_le; intro t ht; exact sub_le_sub_right (le_rightLim f hf t) (R*t)

-- ===== EReal iso tools =====
lemma eadd_cancel (c : ℝ) (x : EReal) : x + (c : EReal) + ((-c : ℝ) : EReal) = x := by
  cases x using EReal.rec with
  | bot => simp
  | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  | top => simp
noncomputable def addIso (c : ℝ) : EReal ≃o EReal where
  toFun x := x + (c : EReal)
  invFun x := x + ((-c : ℝ) : EReal)
  left_inv := by intro x; exact eadd_cancel c x
  right_inv := by intro x; simpa using eadd_cancel (-c) x
  map_rel_iff' := by
    intro a b; constructor
    · intro h
      have h2 : (a + (c : EReal)) + ((-c : ℝ) : EReal) ≤ (b + (c : EReal)) + ((-c : ℝ) : EReal) :=
        add_le_add_left h ((-c : ℝ) : EReal)
      rw [eadd_cancel c a, eadd_cancel c b] at h2; exact h2
    · intro h; exact add_le_add_left h (c : EReal)
lemma emul_cancel (r : ℝ) (hr : 0 < r) (x : EReal) : x * (r : EReal) * ((r⁻¹ : ℝ) : EReal) = x := by
  cases x using EReal.rec with
  | bot => rw [EReal.bot_mul_coe_of_pos hr, EReal.bot_mul_coe_of_pos (by positivity : (0:ℝ) < r⁻¹)]
  | coe xr => rw [← EReal.coe_mul, ← EReal.coe_mul]; congr 1; field_simp [ne_of_gt hr]
  | top => rw [EReal.top_mul_coe_of_pos hr, EReal.top_mul_coe_of_pos (by positivity : (0:ℝ) < r⁻¹)]
noncomputable def mulIso (r : ℝ) (hr : 0 < r) : EReal ≃o EReal where
  toFun x := x * (r : EReal)
  invFun x := x * ((r⁻¹ : ℝ) : EReal)
  left_inv := by intro x; exact emul_cancel r hr x
  right_inv := by intro x; simpa [inv_inv] using emul_cancel (r⁻¹) (by positivity : (0:ℝ) < r⁻¹) x
  map_rel_iff' := by
    intro a b; constructor
    · intro h
      change a * (r : EReal) ≤ b * (r : EReal) at h
      have h2 := mul_le_mul_of_nonneg_right h (EReal.coe_nonneg.mpr (le_of_lt (by positivity : (0:ℝ) < r⁻¹)))
      change (a * (r : EReal)) * ((r⁻¹ : ℝ) : EReal) ≤ (b * (r : EReal)) * ((r⁻¹ : ℝ) : EReal) at h2
      rw [emul_cancel r hr a, emul_cancel r hr b] at h2; exact h2
    · intro h
      change a * (r : EReal) ≤ b * (r : EReal)
      exact mul_le_mul_of_nonneg_right h (EReal.coe_nonneg.mpr (le_of_lt hr))
lemma supNonneg_affine (g : ℝ → ℝ) (c r : ℝ) (hr : 0 < r) :
    supNonneg (fun t => c + r * g t) = (c : EReal) + (r : EReal) * supNonneg g := by
  unfold supNonneg
  let ι := {t : ℝ // 0 ≤ t}
  let G : ι → EReal := fun t => (g (t:ℝ) : EReal)
  have h1 : (fun t : ι => ((c + r * g (t:ℝ) : ℝ) : EReal)) = fun t : ι => (addIso c) ((mulIso r hr) (G t)) := by
    funext t
    change ((c + r * g (t:ℝ) : ℝ) : EReal) = ((g (t:ℝ) : EReal) * (r : EReal)) + (c : EReal)
    rw [EReal.coe_add, EReal.coe_mul]; ac_rfl
  calc
    (⨆ t : ι, ((c + r * g (t:ℝ) : ℝ) : EReal)) = (⨆ t : ι, (addIso c) ((mulIso r hr) (G t))) := by rw [h1]
    _ = (addIso c) (⨆ t : ι, (mulIso r hr) (G t)) := (OrderIso.map_iSup (addIso c) (fun t : ι => (mulIso r hr) (G t))).symm
    _ = (addIso c) ((mulIso r hr) (⨆ t : ι, G t)) := by rw [OrderIso.map_iSup (mulIso r hr) (fun t : ι => G t)]
    _ = (c : EReal) + (⨆ t : ι, G t) * (r : EReal) := by
          change ((⨆ t : ι, G t) * (r : EReal)) + (c : EReal) = (c : EReal) + (⨆ t : ι, G t) * (r : EReal); ac_rfl
    _ = (c : EReal) + (r : EReal) * (⨆ t : ι, G t) := by rw [mul_comm]
lemma supNonneg_div (α : ℝ → ℝ) (R : ℝ) (hR : 0 < R) :
    supNonneg (fun t => α t / R - t) = (((1:ℝ)/R : ℝ) : EReal) * supNonneg (fun t => α t - R * t) := by
  have hfun : (fun t => α t / R - t) = (fun t => 0 + ((1:ℝ)/R) * (α t - R * t)) := by
    funext t; field_simp [ne_of_gt hR]; ring
  rw [hfun]
  have hpos : 0 < (1:ℝ)/R := one_div_pos.mpr hR
  rw [supNonneg_affine _ _ _ hpos]; simp
lemma sup_shift_bound (α : ℝ → ℝ) (R T ell : ℝ) (hR : 0 < R)
    (hL2 : supNonneg (fun t => rightLim α t - R * t) = supNonneg (fun t => α t - R * t)) :
    supNonneg (fun t => -t + (rightLim α t - ell) / R + T)
      = ((T - ell / R : ℝ) : EReal) + supNonneg (fun t => α t / R - t) := by
  have hfun : (fun t => -t + (rightLim α t - ell) / R + T) =
              (fun t => (T - ell / R) + ((1:ℝ)/R) * (rightLim α t - R * t)) := by
    funext t; field_simp [ne_of_gt hR]; ring
  rw [hfun]
  have hpos : 0 < (1:ℝ)/R := one_div_pos.mpr hR
  rw [supNonneg_affine _ _ _ hpos]
  rw [hL2]
  rw [supNonneg_div α R hR]

-- ===== FIFO structures =====
structure FIFOsys where
  c : ℝ
  R : ℝ
  T : ℝ
  l : ℕ → ℝ
  A : ℕ → ℝ
  Q : ℕ → ℝ
  I : ℝ → ℝ
  O : ℝ → ℝ
  hc : 0 < c
  hR : 0 < R
  hRc : R ≤ c
  hl : ∀ k, 0 < l k
  hQnonneg : ∀ n, 0 ≤ Q n
  hO : ∀ n, O (Q n) = (Finset.range n).sum l
  hserv : ∀ t ≥ 0, ∃ s ∈ Set.Icc 0 t, O t ≥ I s + beta R T (t - s)
  hIpacket : ∀ s ≥ 0, ∃ m, I s = (Finset.range m).sum l ∧ s ≤ A m

lemma lemma1_proof (S : FIFOsys) (n : ℕ) :
    ∃ m ≤ n, beta S.R S.T (S.Q n - S.A m) ≤ (Finset.Ico m n).sum S.l := by
  obtain ⟨s, hsIcc, hsineq⟩ := S.hserv (S.Q n) (S.hQnonneg n)
  obtain ⟨m, hIm, hsAm⟩ := S.hIpacket s hsIcc.1
  have hOm : S.O (S.Q n) = (Finset.range n).sum S.l := S.hO n
  have hcore : (Finset.range n).sum S.l ≥ (Finset.range m).sum S.l + beta S.R S.T (S.Q n - S.A m) := by
    have hbeta_ge : beta S.R S.T (S.Q n - s) ≥ beta S.R S.T (S.Q n - S.A m) := by
      apply beta_mono_t S.R S.T S.hR; linarith [hsIcc.2, hsAm]
    rw [hOm, hIm] at hsineq
    linarith
  have hmle : m ≤ n := by
    by_contra hnot
    have hnm : n < m := Nat.lt_of_not_ge hnot
    have hsum_gt : (Finset.range m).sum S.l > (Finset.range n).sum S.l := by
      have hpos : 0 < (Finset.Ico n m).sum S.l := by
        apply Finset.sum_pos
        · intro k hk; exact S.hl k
        · exact ⟨n, by simp [hnm]⟩
      have hIco : (Finset.Ico n m).sum S.l = (Finset.range m).sum S.l - (Finset.range n).sum S.l :=
        Finset.sum_Ico_eq_sub S.l hnm.le
      linarith
    have hbn := beta_nonneg S.R S.T (S.Q n - S.A m)
    linarith
  refine ⟨m, hmle, ?_⟩
  have hdiff : (Finset.range n).sum S.l = (Finset.range m).sum S.l + (Finset.Ico m n).sum S.l := by
    symm; exact Finset.sum_range_add_sum_Ico S.l hmle
  linarith

structure FIFOsysExt extends FIFOsys where
  alpha : ℝ → ℝ
  hαmono : Monotone alpha
  hAmono : Monotone A
  hmaxplus : ∀ m n, m ≤ n → (Finset.Ico m n).sum l + l n ≤ rightLim alpha (A n - A m)
  D : ℕ → ℝ
  hD : ∀ n, D n = Q n + l n / c

noncomputable def deltaBound (S : FIFOsysExt) : EReal :=
  (S.T : EReal) + supNonneg (fun t => S.alpha t / S.R - t)

lemma theorem1_core (S : FIFOsysExt) (n : ℕ) :
    ((S.D n - S.A n : ℝ) : EReal) ≤
      deltaBound S + ((((S.l n) / S.c - (S.l n) / S.R : ℝ) : EReal)) := by
  obtain ⟨m, hm, hbeta_le⟩ := lemma1_proof S.toFIFOsys n
  let ell := S.l n
  let tval := S.A n - S.A m
  have hYnonneg : 0 ≤ (Finset.Ico m n).sum S.l := Finset.sum_nonneg (fun k hk => le_of_lt (S.hl k))
  have hQm : S.Q n - S.A m ≤ ((Finset.Ico m n).sum S.l) / S.R + S.T := beta_inv S.hR hbeta_le
  have hmp := S.hmaxplus m n hm
  have hYle : (Finset.Ico m n).sum S.l ≤ rightLim S.alpha tval - ell := by
    dsimp [tval, ell] at hmp ⊢
    linarith
  have hdiv : ((Finset.Ico m n).sum S.l) / S.R ≤ (rightLim S.alpha tval - ell) / S.R :=
    div_le_div_of_nonneg_right hYle (le_of_lt S.hR)
  have hQm2 : S.Q n - S.A m ≤ (rightLim S.alpha tval - ell) / S.R + S.T := le_trans hQm (add_le_add_left hdiv S.T)
  have ht : 0 ≤ tval := sub_nonneg.mpr (S.hAmono hm)
  have hQreal : S.Q n - S.A n ≤ -tval + (rightLim S.alpha tval - ell) / S.R + S.T := by
    dsimp [tval] at hQm2 ⊢
    linarith
  have hL2 := claim2_proof S.alpha S.hαmono S.R S.hR
  have hsup := sup_shift_bound S.alpha S.R S.T ell S.hR hL2
  have hQere : ((S.Q n - S.A n : ℝ) : EReal) ≤
      supNonneg (fun t => -t + (rightLim S.alpha t - ell) / S.R + S.T) := by
    have hle : ((S.Q n - S.A n : ℝ) : EReal) ≤
        ((-tval + (rightLim S.alpha tval - ell) / S.R + S.T : ℝ) : EReal) := by
      exact_mod_cast hQreal
    exact le_trans hle (le_iSup_of_le ⟨tval, ht⟩ (by rfl))
  have hDn : S.D n - S.A n = (S.Q n - S.A n) + ell / S.c := by
    rw [S.hD n]; dsimp [ell]; ring
  let supN := supNonneg (fun t => S.alpha t / S.R - t)
  have hstep : ((S.D n - S.A n : ℝ) : EReal) ≤ ((S.T - ell / S.R : ℝ) : EReal) + supN + ((ell / S.c : ℝ) : EReal) := by
    rw [hDn, EReal.coe_add]
    have hle := le_trans hQere (le_of_eq hsup)
    dsimp [supN] at hle ⊢
    exact add_le_add_left hle ((ell / S.c : ℝ) : EReal)
  have halg : ((S.T - ell / S.R : ℝ) : EReal) + supN + ((ell / S.c : ℝ) : EReal) =
      ((S.T : EReal) + supN) + (((ell / S.c - ell / S.R : ℝ) : EReal)) := by
    calc
      ((S.T - ell / S.R : ℝ) : EReal) + supN + ((ell / S.c : ℝ) : EReal)
          = ((S.T - ell / S.R : ℝ) : EReal) + ((ell / S.c : ℝ) : EReal) + supN := by ac_rfl
      _ = ((S.T - ell / S.R + ell / S.c : ℝ) : EReal) + supN := by rw [← EReal.coe_add]
      _ = ((S.T + (ell / S.c - ell / S.R) : ℝ) : EReal) + supN := by congr 1 <;> ring
      _ = (S.T : EReal) + ((ell / S.c - ell / S.R : ℝ) : EReal) + supN := by rw [EReal.coe_add]
      _ = (S.T : EReal) + supN + ((ell / S.c - ell / S.R : ℝ) : EReal) := by ac_rfl
  calc
    ((S.D n - S.A n : ℝ) : EReal) ≤ ((S.T - ell / S.R : ℝ) : EReal) + supN + ((ell / S.c : ℝ) : EReal) := hstep
    _ = deltaBound S + ((((S.l n) / S.c - (S.l n) / S.R : ℝ) : EReal)) := by
      dsimp [deltaBound, supN, ell]
      exact halg


-- ===== the four claims of the paper =====

/-- Theorem 1: response time upper bound at a FIFO system. -/
def claim_1 : Prop :=
  ∀ (S : FIFOsysExt) (n : ℕ),
    ((S.D n - S.A n : ℝ) : EReal) ≤
      deltaBound S + ((((S.l n) / S.c - (S.l n) / S.R : ℝ) : EReal))
theorem prove_claim_1 : claim_1 := by
  intro S n
  exact theorem1_core S n

/-- Lemma 1: existence of a dominating packet index. -/
def claim_2 : Prop :=
  ∀ (S : FIFOsys) (n : ℕ),
    ∃ m ≤ n, beta S.R S.T (S.Q n - S.A m) ≤ (Finset.Ico m n).sum S.l
theorem prove_claim_2 : claim_2 := by
  intro S n
  exact lemma1_proof S n

/-- Lemma 2: the right limit does not change the supremum bound. -/
def claim_3 : Prop :=
  ∀ (f : ℝ → ℝ), Monotone f → ∀ (R : ℝ), 0 < R →
    supNonneg (fun t => rightLim f t - R * t) = supNonneg (fun t => f t - R * t)
theorem prove_claim_3 : claim_3 := by
  intro f hf R hR
  exact claim2_proof f hf R hR

/-- Theorem 2: tightness of the improved delay bound. -/
def claim_4 : Prop :=
  ∀ (R T Lmax c l : ℝ) (alpha : ℝ → ℝ),
    0 < R → 0 < Lmax → 0 < c → R ≤ c → 0 < l → l ≤ Lmax →
    Monotone alpha →
    ConcaveOn ℝ (Set.Ici 0) alpha →
    rightLim alpha 0 ≥ Lmax →
    supNonneg (fun t => alpha t / R - t) ≠ ⊤ →
    ∃ (S : FIFOsysExt),
      S.R = R ∧ S.T = T ∧ S.c = c ∧ S.alpha = alpha ∧
      (∃ n : ℕ, S.l n = l ∧
        ((S.D n - S.A n : ℝ) : EReal) = deltaBound S + (((l / S.c - l / S.R : ℝ) : EReal)))

end Audit.A3702
