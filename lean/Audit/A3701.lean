import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3701

open Real
open Set hiding univ
open scoped Classical

variable {p q x y D : ℝ}

theorem cmul_log_pos (hx : 0 < x) : 0 < (x+1)*log (x+1)-x := by
  have h : 0 < x+1 := by linarith
  have h1 := log_lt_sub_one_of_pos (inv_pos.mpr h)
    (show (x+1)⁻¹ ≠ 1 from inv_ne_one.mpr (by linarith))
  rw [log_inv] at h1
  have h2 := mul_lt_mul_of_pos_left h1 h
  rw [mul_sub,mul_inv_cancel₀ h.ne'] at h2
  linarith

theorem cmul_log_two (hx : 0 ≤ x) : 0 ≤ (x+2)*log (x+1)-2*x := by
  let f := fun t : ℝ => (t+2)*log (t+1)-2*t
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f (log (t+1)+(t+1)⁻¹-1) t := by
    have h := (((hasDerivAt_id' t).add_const 2).mul
      (((hasDerivAt_id' t).add_const 1).log (by dsimp;linarith))).sub
        ((hasDerivAt_id' t).const_mul 2)
    convert h using 1
    field_simp
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have h0 : 0 ≤ t := interior_subset ht
    rw [(hd t h0).deriv]
    have h := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < t+1 by linarith))
    rw [log_inv] at h
    linarith
  simpa [f] using hm (show (0:ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from hx) hx

noncomputable def rootL (p t : ℝ) := (t*p+1)^(1/t)
noncomputable def compK (p t : ℝ) := (t*p+1)^((t-1)/t)
noncomputable def rateL (p t : ℝ) := (t*p+1)*log (t*p+1)/t^2 - p/t
noncomputable def testG (p D t : ℝ) := compK p D * rootL p t + p - compK p (D+1) * rootL p (t+1)

theorem rootL_pos (hp : 0 < p) (hx : 0 < x) : 0 < rootL p x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem compK_pos (hp : 0 < p) (hx : 0 < x) : 0 < compK p x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem rootL_compK (hp : 0 < p) (hx : 0 < x) : rootL p x * compK p x = x*p+1 := by
  rw [rootL,compK,← Real.rpow_add (by positivity),show 1/x+(x-1)/x = 1 by field_simp;ring,
    Real.rpow_one]

theorem rateL_pos (hp : 0 < p) (hx : 0 < x) : 0 < rateL p x := by
  unfold rateL
  have h := cmul_log_pos (mul_pos hx hp)
  field_simp
  nlinarith

theorem rootL_deriv (hp : 0 < p) (hx : 0 < x) :
    HasDerivAt (rootL p) (-(rateL p x) / compK p x) x := by
  have ht : 0 < x*p+1 := by positivity
  have h := (((hasDerivAt_id' x).mul_const p).add_const 1).rpow
    ((hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x) hx.ne') ht
  convert h using 1
  · rfl
  have hw := rootL_compK hp hx
  have hh := compK_pos hp hx
  have h1 : 1/x-1 = -((x-1)/x) := by field_simp;ring
  rw [h1,Real.rpow_neg ht.le,show (x*p+1)^((x-1)/x) = compK p x from rfl,
    show (x*p+1)^(1/x) = rootL p x from rfl,rateL]
  field_simp
  linear_combination log (x*p+1) * hw

theorem rateL_deriv (hp : 0 < p) (hx : 0 < x) :
    HasDerivAt (rateL p) ((2*(x*p)-(x*p+2)*log (x*p+1))/x^3) x := by
  have ht : 0 < x*p+1 := by positivity
  have a := ((hasDerivAt_id' x).mul_const p).add_const 1
  have h := ((a.mul (a.log ht.ne')).fun_div ((hasDerivAt_id' x).pow 2)
    (pow_ne_zero 2 hx.ne')).fun_sub ((hasDerivAt_const x p).fun_div (hasDerivAt_id' x) hx.ne')
  convert h using 1
  · rfl
  simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

theorem rateL_anti (hp : 0 < p) : AntitoneOn (rateL p) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun _ h => (rateL_deriv hp h).continuousAt.continuousWithinAt
  · exact fun _ h => (rateL_deriv hp (interior_subset h)).differentiableAt.differentiableWithinAt
  intro t ht
  have h0 : 0 < t := interior_subset ht
  rw [(rateL_deriv hp h0).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [cmul_log_two (mul_pos h0 hp).le])
    (by positivity)

theorem rootL_anti (hp : 0 < p) : StrictAntiOn (rootL p) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun _ h => (rootL_deriv hp h).continuousAt.continuousWithinAt
  intro t ht
  have h0 : 0 < t := interior_subset ht
  rw [(rootL_deriv hp h0).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (rateL_pos hp h0)) (compK_pos hp h0)

noncomputable def logK1 (p x : ℝ) := log (x*p+1)/x^2 + ((x-1)/x)*(p/(x*p+1))
noncomputable def logK2 (p x : ℝ) :=
  (x*p*(2+3*x*p-x^2*p)-2*(x*p+1)^2*log (x*p+1))/(x^3*(x*p+1)^2)

theorem logK_deriv (hp : 0 < p) (hx : 0 < x) :
    HasDerivAt (fun t => log (compK p t)) (logK1 p x) x := by
  have ht : 0 < x*p+1 := by positivity
  have hd := (((hasDerivAt_id' x).sub_const 1).fun_div (hasDerivAt_id' x) hx.ne').mul
    ((((hasDerivAt_id' x).mul_const p).add_const 1).log ht.ne')
  have h : HasDerivAt (fun t => ((t-1)/t)*log (t*p+1)) (logK1 p x) x := by
    convert hd using 1
    unfold logK1
    field_simp
    ring
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with t ht'
  exact Real.log_rpow (show 0 < t*p+1 by positivity) _

theorem logK1_deriv (hp : 0 < p) (hx : 0 < x) :
    HasDerivAt (logK1 p) (logK2 p x) x := by
  have ht : 0 < x*p+1 := by positivity
  have a := ((hasDerivAt_id' x).mul_const p).add_const 1
  have hd := ((a.log ht.ne').fun_div ((hasDerivAt_id' x).pow 2)
    (pow_ne_zero 2 hx.ne')).add ((((hasDerivAt_id' x).sub_const 1).fun_div
      (hasDerivAt_id' x) hx.ne').mul ((hasDerivAt_const x p).fun_div a ht.ne'))
  convert hd using 1
  · rfl
  simp only [logK2,Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

theorem logK2_negative (hp : 0 < p) (hx : 0 < x) : logK2 p x < 0 := by
  apply div_neg_of_neg_of_pos _ (by positivity)
  have h := cmul_log_two (mul_pos hx hp).le
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ x*p+2 by positivity)
  rw [mul_zero]
  have h1 : 0 < (x*p)^3+x^3*p^2*(x*p+2) := by positivity
  linear_combination 2*(x*p+1)^2*h + h1

theorem logK1_anti (hp : 0 < p) : StrictAntiOn (logK1 p) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun _ h => (logK1_deriv hp h).continuousAt.continuousWithinAt
  intro t ht
  have h0 : 0 < t := interior_subset ht
  rw [(logK1_deriv hp h0).deriv]
  exact logK2_negative hp h0

theorem logK_second (hp : 0 < p) (hx : 0 < x) :
    deriv^[2] (fun t => log (compK p t)) x = logK2 p x := by
  rw [Function.iterate_succ_apply',Function.iterate_one]
  apply HasDerivAt.deriv
  apply (logK1_deriv hp hx).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with t ht
  exact (logK_deriv hp ht).deriv

def claim_1 : Prop :=
  ∀ p x : ℝ, 0 < p → 0 < x →
    deriv^[2] (fun t => log (compK p t)) x = logK2 p x ∧ 0 < logK2 p x

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  exact (logK2_negative one_pos one_pos).not_ge (h 1 1 one_pos one_pos).2.le

def claim_2 : Prop :=
  ∀ p : ℝ, 0 < p → StrictConcaveOn ℝ (Ioi 0) (fun t => log (compK p t)) ∧
    StrictMonoOn (fun x => compK p x / compK p (x+1)) (Ioi 0)

theorem prove_claim_2 : claim_2 := by
  intro p hp
  constructor
  · apply strictConcaveOn_of_deriv2_neg (convex_Ioi _)
    · exact fun _ h => (logK_deriv hp h).continuousAt.continuousWithinAt
    intro t ht
    have h0 : 0 < t := interior_subset ht
    rw [logK_second hp h0]
    exact logK2_negative hp h0
  let f := fun t => log (compK p t) - log (compK p (t+1))
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (logK1 p t - logK1 p (t+1)) t := by
    have h := (logK_deriv hp ht).fun_sub
      ((logK_deriv hp (show 0 < t+1 by linarith)).comp t ((hasDerivAt_id' t).add_const 1))
    rw [mul_one] at h
    exact h
  have hm : StrictMonoOn f (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun _ h => (hd _ h).continuousAt.continuousWithinAt
    intro t ht
    have h0 : 0 < t := interior_subset ht
    rw [(hd _ h0).deriv]
    exact sub_pos.mpr (logK1_anti hp h0 (show 0 < t+1 by linarith) (by linarith))
  intro a ha b hb hab
  have hh (t : ℝ) (ht : 0 < t) := div_pos (compK_pos hp ht) (compK_pos hp (show 0 < t+1 by linarith))
  apply (Real.log_lt_log_iff (hh a ha) (hh b hb)).mp
  rw [Real.log_div (compK_pos hp ha).ne' (compK_pos hp (show 0 < a+1 by exact add_pos ha one_pos)).ne',
    Real.log_div (compK_pos hp hb).ne' (compK_pos hp (show 0 < b+1 by exact add_pos hb one_pos)).ne']
  exact hm ha hb hab

def claim_3 : Prop :=
  ∀ p x : ℝ, 0 < p → 0 < x →
    (x*p+1)*log (x*p+1)/x^2-p/x ≥ ((x+1)*p+1)*log ((x+1)*p+1)/(x+1)^2-p/(x+1) ∧
    0 < rateL p (x+1) ∧
    deriv (rateL p) x = (2*p*x-(p*x+2)*log (p*x+1))/x^3 ∧ deriv (rateL p) x ≤ 0

theorem prove_claim_3 : claim_3 := by
  intro p x hp hx
  have h1 : 0 < x+1 := by linarith
  refine ⟨rateL_anti hp hx h1 (by linarith),rateL_pos hp h1,?_,?_⟩
  · rw [(rateL_deriv hp hx).deriv,mul_comm p x]
    ring
  rw [(rateL_deriv hp hx).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [cmul_log_two (mul_pos hx hp).le])
    (by positivity)

theorem testG_deriv (hp : 0 < p) (hx : 0 < x) (D : ℝ) :
    HasDerivAt (testG p D)
      (compK p D * (-rateL p x / compK p x) -
        compK p (D+1) * (-rateL p (x+1) / compK p (x+1))) x := by
  have hx1 : 0 < x+1 := by linarith
  have h := (rootL_deriv hp hx1).comp x ((hasDerivAt_id' x).add_const 1)
  rw [mul_one] at h
  exact ((((rootL_deriv hp hx).const_mul _).add_const _).fun_sub (h.const_mul _))

theorem testG_dec (hp : 0 < p) (hx : 0 < x) (hd : x < D) :
    deriv (testG p D) x < 0 := by
  have hd0 : 0 < D := hx.trans hd
  have h1 : 0 < x+1 := by linarith
  have h2 : 0 < D+1 := by linarith
  have h := (prove_claim_2 p hp).2 hx hd0 hd
  have he : compK p (D+1) / compK p (x+1) < compK p D / compK p x := by
    rw [div_lt_div_iff₀ (compK_pos hp h1) (compK_pos hp hx)]
    rw [div_lt_div_iff₀ (compK_pos hp h1) (compK_pos hp h2)] at h
    rwa [mul_comm (compK p (D+1))]
  have hm : rateL p (x+1) ≤ rateL p x := rateL_anti hp hx h1 (by linarith)
  have hu := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hm
    he (div_pos (compK_pos hp h2) (compK_pos hp h1)).le (rateL_pos hp hx)
  rw [(testG_deriv hp hx D).deriv]
  linear_combination hu

theorem testG_zero (hp : 0 < p) (hd : 0 < D) : testG p D D = 0 := by
  rw [testG,mul_comm (compK p D),mul_comm (compK p (D+1)),rootL_compK hp hd,
    rootL_compK hp (by linarith)]
  ring

theorem testG_anti (hp : 0 < p) (D : ℝ) : StrictAntiOn (testG p D) (Ioc 0 D) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun _ ht => (testG_deriv hp ht.1 D).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Ioc] at ht
  exact testG_dec hp ht.1 ht.2

def claim_4 : Prop :=
  ∀ D p : ℝ, 1 ≤ D → 0 < p → StrictAntiOn (testG p D) (Ioo 0 D) ∧
    testG p D D = 0 ∧ ∀ x : ℝ, 0 < x → x < D → 0 < testG p D x

theorem prove_claim_4 : claim_4 := by
  intro D p hd hp
  have hd0 : 0 < D := by linarith
  have he := testG_zero hp hd0
  exact ⟨(testG_anti hp D).mono Ioo_subset_Ioc_self,he,fun x hx h =>
    he ▸ testG_anti hp D ⟨hx,h.le⟩ ⟨hd0,le_rfl⟩ h⟩

def claim_5 : Prop :=
  ∀ p x : ℝ, 0 < p → 0 < x →
    x*p*(2+3*x*p-x^2*p)/(2*(x*p+1)^2) < log (x*p+1) ∧
    deriv (fun t => log (t*p+1)-t*p*(2+3*t*p-t^2*p)/(2*(t*p+1)^2)) x =
      x^2*p^2*(p*(x+2)+3)/(2*(x*p+1)^3) ∧ 0 < x^2*p^2*(p*(x+2)+3)/(2*(x*p+1)^3)

theorem prove_claim_5 : claim_5 := by
  intro p x hp hx
  have ht : 0 < x*p+1 := by positivity
  refine ⟨?_,?_,by positivity⟩
  · rw [div_lt_iff₀ (by positivity)]
    have hh := logK2_negative hp hx
    rw [logK2,div_lt_iff₀ (by positivity),zero_mul] at hh
    linarith
  have a := (hasDerivAt_id' x).mul_const p
  have b := a.add_const 1
  have h := (b.log ht.ne').fun_sub ((a.mul ((((hasDerivAt_id' x).const_mul 3).mul_const p
    |>.const_add 2).fun_sub (((hasDerivAt_id' x).pow 2).mul_const p))).fun_div
    ((b.pow 2).const_mul 2) (by simp only [Pi.pow_apply];positivity))
  convert h.deriv using 1
  simp only [Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat]
  field_simp
  ring

def claim_6 : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → (a+1)^(1/a) > (b+1)^(1/b)

theorem prove_claim_6 : claim_6 := by
  intro a b ha hb
  simpa [rootL] using rootL_anti one_pos ha (ha.trans hb) hb

def claim_7 : Prop :=
  ∀ p D x : ℝ, 0 < p → 1 ≤ D → 1 ≤ x → x ≤ D →
    compK p D * rootL p x + p ≥ compK p (D+1) * rootL p (x+1) ∧
    (compK p D * rootL p x + p = compK p (D+1) * rootL p (x+1) ↔ x = D)

theorem prove_claim_7 : claim_7 := by
  intro p D x hp hD hx h
  rcases h.eq_or_lt with rfl|hlt
  · have he := sub_eq_zero.mp (testG_zero hp (show 0 < x by linarith))
    exact ⟨he.ge,iff_of_true he rfl⟩
  have hpos := sub_pos.mp ((prove_claim_4 D p hD hp).2.2 x (by linarith) hlt)
  exact ⟨hpos.le,iff_of_false hpos.ne' hlt.ne⟩

theorem rootL_pow {d : ℕ} (hp : 0 < p) (hd : 0 < d) :
    rootL p d ^ d = d*p+1 := by
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [rootL,← Real.rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ h.ne',Real.rpow_one]

theorem rootL_succ_pow (p : ℝ) (hp : 0 < p) (d : ℕ) :
    rootL p (d+1) ^ d = compK p (d+1) := by
  rw [rootL,compK,← Real.rpow_mul_natCast (by positivity),add_sub_cancel_right,one_div,div_eq_inv_mul]

variable {V W : Type}

theorem expand_prod {a : ℝ} (ha : 0 < a) (hp : 0 < p) (S : Finset V) (u v : V → ℝ)
    (h1 : ∀ i ∈ S, 1 ≤ v i) (h2 : ∀ i ∈ S, (a+p)*v i ≤ a*u i + p) :
    (a+p)*(∏ i ∈ S, v i) ≤ a*(∏ i ∈ S, u i)+p ∧
    ((a+p)*(∏ i ∈ S, v i) = a*(∏ i ∈ S, u i)+p → ∀ i ∈ S, (a+p)*v i = a*u i+p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hy := h1 i (Finset.mem_insert_self _ _)
    have hxy := h2 i (Finset.mem_insert_self _ _)
    have h3 (j) (hj : j ∈ insert i S) : v j ≤ u j := by
      apply le_of_mul_le_mul_left _ ha
      nlinarith [h1 j hj,h2 j hj]
    have hu := h3 i (Finset.mem_insert_self _ _)
    obtain ⟨hl,he⟩ := ih (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
      (fun j hj => h2 j (Finset.mem_insert_of_mem hj))
    have hz : 1 ≤ ∏ j ∈ S, u j := Finset.one_le_prod₀
      (fun j hj => (h1 j (Finset.mem_insert_of_mem hj)).trans (h3 j (Finset.mem_insert_of_mem hj)))
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    let m := ∏ j ∈ S, u j
    let n := ∏ j ∈ S, v j
    have hleft : (a+p)*(v i*n) ≤ v i*(a*m+p) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hl (by linarith)
    have hrest : v i*(a*m+p)+(a*u i+p-(a+p)*v i) ≤ a*(u i*m)+p := by
      have : 0 ≤ a*(u i-v i)*(m-1) :=
        mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hu)) (sub_nonneg.mpr hz)
      linarith
    refine ⟨by change (a+p)*(v i*n) ≤ a*(u i*m)+p;linarith,?_⟩
    intro eq j hj
    change (a+p)*(v i*n) = a*(u i*m)+p at eq
    rcases Finset.mem_insert.mp hj with rfl|hj
    · linarith
    apply he _ j hj
    have eq' : v i*((a+p)*n) = v i*(a*m+p) := by rw [mul_left_comm];linarith
    exact mul_left_cancel₀ (show v i ≠ 0 by linarith) eq'

def claim_8 : Prop :=
  ∀ (V : Type) (S : Finset V) (d : V → ℝ) (p : ℝ), 0 < p → 0 < S.card →
    (∀ i ∈ S, 1 ≤ d i ∧ d i ≤ S.card) →
      let B := rootL p (S.card+1)
      (∏ i ∈ S, rootL p (d i)) + p ≥ B*(∏ i ∈ S, rootL p (d i+1)) ∧
      ((∏ i ∈ S, rootL p (d i)) + p = B*(∏ i ∈ S, rootL p (d i+1)) ↔
        ∀ i ∈ S, d i = S.card)

theorem prove_claim_8 : claim_8 := by
  intro V S d p hp hD hd B
  let D : ℝ := S.card
  let A := rootL p D
  have h1 : 1 ≤ D := by unfold D;exact_mod_cast (show 1 ≤ S.card from hD)
  have h0 : 0 < D := by linarith
  have hA : 0 < A := rootL_pos hp h0
  have hB : 0 < B := rootL_pos hp (show 0 < D+1 by linarith)
  let a := D*p+1
  have ha : 0 < a := by unfold a;positivity
  let u := fun i => rootL p (d i)/A
  let v := fun i => rootL p (d i+1)/B
  have hau (i) : a*u i = compK p D * rootL p (d i) := by
    change (D*p+1)*(rootL p (d i)/rootL p D) = _
    rw [← rootL_compK hp h0]
    field_simp [(rootL_pos hp h0).ne']
  have hbv (i) : (a+p)*v i = compK p (D+1) * rootL p (d i+1) := by
    change (D*p+1+p)*(rootL p (d i+1)/rootL p (D+1)) = _
    rw [show D*p+1+p = (D+1)*p+1 by ring,← rootL_compK hp (show 0 < D+1 by linarith)]
    field_simp [(rootL_pos hp (show 0 < D+1 by linarith)).ne']
  have h2 (i) (hi : i ∈ S) : 1 ≤ v i := by
    apply (one_le_div hB).mpr
    exact (rootL_anti hp).antitoneOn (show 0 < d i+1 by linarith [(hd i hi).1])
      (show 0 < D+1 by linarith) (add_le_add_left (hd i hi).2 _)
  have h3 (i) (hi : i ∈ S) : (a+p)*v i ≤ a*u i+p := by
    rw [hau,hbv]
    exact (prove_claim_7 p D (d i) hp h1 (hd i hi).1 (hd i hi).2).1
  have he : a*(∏ i ∈ S, u i) = ∏ i ∈ S, rootL p (d i) := by
    unfold u
    rw [Finset.prod_div_distrib,Finset.prod_const,
      show A^S.card = a from rootL_pow hp hD,mul_div_cancel₀ _ ha.ne']
  have hf : (a+p)*(∏ i ∈ S, v i) = B*(∏ i ∈ S, rootL p (d i+1)) := by
    have ht : a+p = B*B^S.card := by
      rw [mul_comm,← pow_succ]
      have e := rootL_pow hp (Nat.succ_pos S.card)
      rw [Nat.cast_succ] at e
      change _ = rootL p ((S.card:ℝ)+1) ^ (S.card+1)
      rw [e]
      unfold a D; ring
    unfold v
    rw [Finset.prod_div_distrib,Finset.prod_const,ht,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hB.ne')]
  obtain ⟨hl,hr⟩ := expand_prod ha hp S u v h2 h3
  rw [he,hf] at hl hr
  refine ⟨hl,fun h i hi => ?_,fun h => ?_⟩
  · have hh := hr h.symm i hi
    rw [hau,hbv] at hh
    exact (prove_claim_7 p D (d i) hp h1 (hd i hi).1 (hd i hi).2).2.mp hh.symm
  have hu : ∏ i ∈ S, u i = 1 := Finset.prod_eq_one fun i hi => by
    unfold u;rw [h i hi];exact div_self hA.ne'
  have hv : ∏ i ∈ S, v i = 1 := Finset.prod_eq_one fun i hi => by
    unfold v;rw [h i hi];exact div_self hB.ne'
  rw [← he,← hf,hu,hv,mul_one,mul_one]

open Finset

variable (G : SimpleGraph V)

def stableIn (S : Finset V) : Prop := ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j

noncomputable def part (S : Finset V) (z : V → ℝ) :=
  ∑ T ∈ S.powerset, if stableIn G T then ∏ i ∈ T, z i else 0

noncomputable def indep (S : Finset V) := (S.powerset.filter (stableIn G)).card

noncomputable def indPoly (S : Finset V) (p : ℝ) := part G S (fun _ => p)

noncomputable def nb (S : Finset V) (i : V) := S.filter (G.Adj i)

noncomputable def deg (S : Finset V) (i : V) := (nb G S i).card

theorem nb_mem {S : Finset V} {i j : V} : j ∈ nb G S i ↔ j ∈ S ∧ G.Adj i j := Finset.mem_filter

theorem nb_sub (S : Finset V) (i : V) : nb G S i ⊆ S := Finset.filter_subset _ _

theorem nb_mono {S T : Finset V} (h : S ⊆ T) (i : V) : nb G S i ⊆ nb G T i :=
  fun _ hj => (nb_mem G).mpr ⟨h ((nb_mem G).mp hj).1,((nb_mem G).mp hj).2⟩

theorem deg_mono {S T : Finset V} (h : S ⊆ T) (i : V) : deg G S i ≤ deg G T i :=
  Finset.card_le_card (nb_mono G h i)

theorem center_out (S : Finset V) (i : V) : i ∉ nb G S i :=
  fun hi => ((nb_mem G).mp hi).2.ne rfl

theorem deg_pos {S : Finset V} {i j : V} (hj : j ∈ S) (h : G.Adj i j) : 0 < deg G S i :=
  Finset.card_pos.mpr ⟨j,(nb_mem G).mpr ⟨hj,h⟩⟩

theorem part_one (S : Finset V) : indPoly G S 1 = indep G S := by
  simp [indPoly,part,indep,Finset.sum_boole]

theorem poly_expansion (S : Finset V) (p : ℝ) :
    indPoly G S p = ∑ T ∈ S.powerset.filter (stableIn G), p^T.card := by
  simp [indPoly,part,Finset.sum_filter]

theorem part_empty (z : V → ℝ) : part G ∅ z = 1 := by
  simp [part,stableIn]

theorem part_pos (S : Finset V) (z : V → ℝ) (hz : ∀ i ∈ S, 0 ≤ z i) : 0 < part G S z := by
  apply Finset.sum_pos'
  · intro T ht
    split
    · exact Finset.prod_nonneg fun i hi => hz i (Finset.mem_powerset.mp ht hi)
    exact le_rfl
  exact ⟨∅,by simp,by simp [stableIn]⟩

variable [DecidableEq V]

noncomputable def closedN (S : Finset V) (i : V) := insert i (nb G S i)
noncomputable def restV (S : Finset V) (i : V) := S \ closedN G S i

theorem closed_mem {S : Finset V} {i j : V} :
    j ∈ closedN G S i ↔ j = i ∨ j ∈ S ∧ G.Adj i j := by
  rw [closedN,Finset.mem_insert,nb_mem]

theorem closed_card (S : Finset V) (i : V) : (closedN G S i).card = deg G S i + 1 :=
  Finset.card_insert_of_notMem (center_out G _ _)

theorem closed_sub {S : Finset V} {i : V} (hi : i ∈ S) : closedN G S i ⊆ S :=
  Finset.insert_subset hi (nb_sub G _ _)

theorem rest_mem {S : Finset V} {i j : V} :
    j ∈ restV G S i ↔ j ∈ S ∧ j ≠ i ∧ ¬ G.Adj i j := by
  rw [restV,Finset.mem_sdiff,closed_mem]
  tauto

theorem rest_sub (S : Finset V) (i : V) : restV G S i ⊆ S.erase i := by
  intro j hj
  obtain ⟨h,h',_⟩ := (rest_mem G).mp hj
  exact Finset.mem_erase.mpr ⟨h',h⟩

theorem rest_lt {S : Finset V} {i : V} (hi : i ∈ S) : (restV G S i).card < S.card :=
  (Finset.card_le_card (rest_sub G S i)).trans_lt (Finset.card_erase_lt_of_mem hi)

theorem stable_insert (T : Finset V) (i : V) :
    stableIn G (insert i T) ↔ stableIn G T ∧ ∀ j ∈ T, ¬ G.Adj i j := by
  constructor
  · intro h
    exact ⟨fun j hj k hk => h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk),
      fun j hj => h i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)⟩
  rintro ⟨h,ha⟩ u hu v hv e
  rcases Finset.mem_insert.mp hu with rfl|hu'
  · rcases Finset.mem_insert.mp hv with rfl|hv'
    · exact e.ne rfl
    exact ha _ hv' e
  rcases Finset.mem_insert.mp hv with rfl|hv'
  · exact ha _ hu' e.symm
  exact h _ hu' _ hv' e

theorem part_recur {S : Finset V} {i : V} (hi : i ∈ S) (z : V → ℝ) :
    part G S z = part G (S.erase i) z + z i * part G (restV G S i) z := by
  let f := fun T : Finset V => if stableIn G T then ∏ j ∈ T, z j else 0
  change (∑ T ∈ S.powerset, f T) = _
  conv_lhs => rw [← Finset.insert_erase hi,Finset.sum_powerset_insert (Finset.notMem_erase i S)]
  apply congrArg ((∑ T ∈ (S.erase i).powerset, f T) + ·)
  change _ = z i * ∑ T ∈ (restV G S i).powerset, f T
  rw [Finset.mul_sum]
  symm
  apply Eq.trans _ (Finset.sum_subset (Finset.powerset_mono.mpr (rest_sub G S i)) (f := fun T => f (insert i T)) ?_)
  · apply Finset.sum_congr rfl
    intro T ht
    have hs := Finset.mem_powerset.mp ht
    have hne : i ∉ T := fun h => ((rest_mem G).mp (hs h)).2.1 rfl
    have hh : ∀ j ∈ T, ¬ G.Adj i j := fun j hj => ((rest_mem G).mp (hs hj)).2.2
    simp [f,stable_insert,and_iff_left hh,Finset.prod_insert hne]
  intro T ht hn
  suffices ¬stableIn G (insert i T) by simp [f,this]
  intro h
  apply hn
  refine Finset.mem_powerset.mpr fun j hj => ?_
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp (Finset.mem_powerset.mp ht hj)
  exact (rest_mem G).mpr ⟨hm,hne,((stable_insert G _ _).mp h).2 _ hj⟩

def claim_9 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (w : V), w ∈ S →
    indep G S = indep G (S.erase w) + indep G (restV G S w) ∧
    ∀ p : ℝ, indPoly G S p = indPoly G (S.erase w) p + p * indPoly G (restV G S w) p

theorem prove_claim_9 : claim_9 := by
  intro V di G S w hw
  refine ⟨?_,fun _ => part_recur G hw _⟩
  have h : indPoly G S 1 = indPoly G (S.erase w) 1 + 1 * indPoly G (restV G S w) 1 :=
    part_recur G hw _
  rw [part_one,part_one,part_one,one_mul] at h
  exact_mod_cast h

noncomputable def low (S : Finset V) (p : ℝ) :=
  ∏ i ∈ S, rootL p (deg G S i+1)

def cluster (S : Finset V) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → closedN G S i = closedN G S j

theorem not_close {S : Finset V} {i j : V} (hi : i ∈ S) (hj : j ∈ S) :
    i ∈ closedN G S j ↔ j ∈ closedN G S i := by
  simp only [closed_mem,hi,hj,true_and,G.adj_comm j i,eq_comm (a := i)]

theorem cluster_mono {S T : Finset V} (h : S ⊆ T) (ht : cluster G T) : cluster G S := by
  intro i hi j hj he
  ext v
  have iff (u) (hu : u ∈ S) : v ∈ closedN G S u ↔ v ∈ S ∧ v ∈ closedN G T u := by
    rw [closed_mem,closed_mem]
    constructor
    · rintro (rfl|⟨h1,h2⟩)
      · exact ⟨hu,Or.inl rfl⟩
      exact ⟨h1,Or.inr ⟨h h1,h2⟩⟩
    exact fun ⟨h1,h2⟩ => h2.imp id fun h3 => ⟨h1,h3.2⟩
  rw [iff i hi,iff j hj,ht i (h hi) j (h hj) he]

theorem nb_erase (S : Finset V) (i j : V) : nb G (S.erase i) j = (nb G S j).erase i := by
  ext u
  simp only [nb_mem,Finset.mem_erase,and_assoc]

theorem deg_erase_adj {S : Finset V} {i j : V} (hi : i ∈ S) (h : G.Adj i j) :
    deg G (S.erase i) j + 1 = deg G S j := by
  rw [deg,deg,nb_erase]
  exact Finset.card_erase_add_one ((nb_mem G).mpr ⟨hi,h.symm⟩)

theorem deg_erase_ne {S : Finset V} {i j : V} (h : ¬G.Adj i j) :
    deg G (S.erase i) j = deg G S j := by
  rw [deg,nb_erase,Finset.erase_eq_of_notMem (by rw [nb_mem,G.adj_comm];tauto)]
  rfl

theorem rest_eq (S : Finset V) (i : V) : S.erase i \ nb G S i = restV G S i := by
  ext j
  rw [Finset.mem_sdiff,Finset.mem_erase,nb_mem,rest_mem]
  tauto

theorem sub_erase (S : Finset V) (i : V) : nb G S i ⊆ S.erase i :=
  fun _ h => Finset.mem_erase.mpr ⟨fun he => center_out G _ _ (he ▸ h),nb_sub G _ _ h⟩

theorem prod_split (S : Finset V) (i : V) (f : V → ℝ) :
    (∏ u ∈ S.erase i, f u) =
      (∏ u ∈ restV G S i, f u) * ∏ u ∈ nb G S i, f u := by
  rw [← rest_eq,Finset.prod_sdiff (sub_erase G S i)]

noncomputable def beforeL (S : Finset V) (i : V) (p : ℝ) :=
  ∏ j ∈ nb G S i, rootL p (deg G S j + 1)

noncomputable def afterL (S : Finset V) (i : V) (p : ℝ) :=
  ∏ j ∈ nb G S i, rootL p (deg G S j)

noncomputable def remoteL (S : Finset V) (i : V) (p : ℝ) :=
  ∏ j ∈ restV G S i, rootL p (deg G S j+1)

theorem low_factor {S : Finset V} {i : V} (hi : i ∈ S) (p : ℝ) :
    low G S p = rootL p (deg G S i+1) * (remoteL G S i p * beforeL G S i p) ∧
    low G (S.erase i) p = remoteL G S i p * afterL G S i p := by
  constructor
  · unfold low
    rw [← Finset.mul_prod_erase _ _ hi,prod_split G S i]
    rfl
  unfold low remoteL afterL
  rw [prod_split G S i]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    rw [deg_erase_ne G ((rest_mem G).mp hj).2.2]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← Nat.cast_add_one,deg_erase_adj G hi ((nb_mem G).mp hj).2]

theorem remoteL_pos (S : Finset V) (i : V) (hp : 0 < p) : 0 < remoteL G S i p :=
  Finset.prod_pos fun _ _ => rootL_pos hp (by positivity)

theorem low_remote (S : Finset V) (i : V) (hp : 0 < p) :
    remoteL G S i p ≤ low G (restV G S i) p ∧
    (remoteL G S i p = low G (restV G S i) p ↔
      ∀ j ∈ restV G S i, nb G S j ⊆ restV G S i) := by
  let T := restV G S i
  have hs : T ⊆ S := Finset.sdiff_subset
  have h1 (j : V) : rootL p (deg G S j+1) ≤ rootL p (deg G T j+1) :=
    (rootL_anti hp).antitoneOn (show (0:ℝ) < deg G T j+1 by positivity)
      (show (0:ℝ) < deg G S j+1 by positivity) (by exact_mod_cast Nat.succ_le_succ (deg_mono G hs j))
  refine ⟨Finset.prod_le_prod₀ (fun j _ => (rootL_pos hp (by positivity)).le)
    (fun j _ => h1 j),?_,?_⟩
  · intro he j hj k hk
    by_contra hn
    have hlt : deg G T j < deg G S j := Finset.card_lt_card
      ⟨nb_mono G hs j,fun h => hn (nb_sub G T j (h hk))⟩
    have hlt' : rootL p (deg G S j+1) < rootL p (deg G T j+1) :=
      rootL_anti hp (show (0:ℝ) < deg G T j+1 by positivity)
        (show (0:ℝ) < deg G S j+1 by positivity) (by exact_mod_cast Nat.succ_lt_succ hlt)
    exact he.not_lt (Finset.prod_lt_prod₀ (fun j _ => rootL_pos hp (by positivity))
      (fun a _ => h1 a) ⟨j,hj,hlt'⟩)
  intro h
  apply Finset.prod_congr rfl
  intro j hj
  have he : nb G T j = nb G S j := Finset.Subset.antisymm (nb_mono G hs j)
    (fun k hk => (nb_mem G).mpr ⟨h j hj hk,((nb_mem G).mp hk).2⟩)
  change _ = rootL p (deg G T j+1)
  rw [deg,deg,he]

def maximumAt (S : Finset V) (i : V) : Prop := i ∈ S ∧ ∀ j ∈ S, deg G S j ≤ deg G S i

theorem low_local {S : Finset V} {i : V} (h : maximumAt G S i) (hp : 0 < p) :
    rootL p (deg G S i+1)*beforeL G S i p ≤ afterL G S i p + p ∧
    (afterL G S i p + p = rootL p (deg G S i+1)*beforeL G S i p ↔
      ∀ j ∈ nb G S i, deg G S j = deg G S i) := by
  by_cases he : nb G S i = ∅
  · simp [beforeL,afterL,deg,he,rootL,add_comm]
  have hb (j) (hj : j ∈ nb G S i) : 1 ≤ (deg G S j : ℝ) ∧ (deg G S j:ℝ) ≤ (nb G S i).card := by
    obtain ⟨hs,ha⟩ := (nb_mem G).mp hj
    exact ⟨by exact_mod_cast (show 1 ≤ deg G S j from deg_pos G h.1 ha.symm),
      by exact_mod_cast h.2 _ hs⟩
  have ht := prove_claim_8 V (nb G S i) (fun j => deg G S j) p hp (Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr he)) hb
  simpa only [afterL,beforeL,deg,Nat.cast_inj,ge_iff_le] using ht

def wholeClique (S : Finset V) (i : V) : Prop :=
  ∀ j ∈ closedN G S i, closedN G S j = closedN G S i

theorem cluster_whole {S : Finset V} {i : V} (hc : cluster G S) (hi : i ∈ S) :
    wholeClique G S i := by
  intro j hj
  rcases (closed_mem G).mp hj with rfl|⟨hs,ha⟩
  · rfl
  exact (hc i hi j hs ha).symm

theorem whole_iff {S : Finset V} {i : V} (hi : i ∈ S) :
    wholeClique G S i ↔ (∀ j ∈ nb G S i, deg G S j = deg G S i) ∧
      ∀ j ∈ restV G S i, nb G S j ⊆ restV G S i := by
  constructor
  · intro h
    constructor
    · intro j hj
      apply Nat.succ.inj
      change deg G S j + 1 = deg G S i + 1
      rw [← closed_card,← closed_card,h j (Finset.mem_insert_of_mem hj)]
    intro j hj k hk
    have hm := (Finset.mem_sdiff.mp hj).1
    refine Finset.mem_sdiff.mpr ⟨nb_sub G S _ hk,fun hki => (Finset.mem_sdiff.mp hj).2 ?_⟩
    rw [← h k hki]
    exact (closed_mem G).mpr (.inr ⟨hm,((nb_mem G).mp hk).2.symm⟩)
  rintro ⟨hd,hb⟩ j hj
  rcases Finset.mem_insert.mp hj with rfl|hj'
  · rfl
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [closed_card,closed_card,hd _ hj'])
  intro k hk
  by_contra hn
  have hr := Finset.mem_sdiff.mpr (show k ∈ S ∧ k ∉ closedN G S i from
    ⟨closed_sub G (nb_sub G S i hj') hk,hn⟩)
  have ha : G.Adj j k := ((closed_mem G).mp hk).resolve_left (fun he => hn (he ▸ hj)) |>.2
  exact (Finset.mem_sdiff.mp (hb k hr ((nb_mem G).mpr ⟨nb_sub G S i hj',ha.symm⟩))).2 hj

theorem restore_cluster {S : Finset V} {i : V} (hi : i ∈ S)
    (hc : wholeClique G S i) (ht : cluster G (restV G S i)) : cluster G S := by
  have hr := ((whole_iff G hi).mp hc).2
  have he (j) (hj : j ∈ restV G S i) : closedN G S j = closedN G (restV G S i) j := by
    unfold closedN
    have hh : nb G S j = nb G (restV G S i) j :=
      Finset.Subset.antisymm (fun k hk => (nb_mem G).mpr ⟨hr _ hj hk,((nb_mem G).mp hk).2⟩)
        (nb_mono G Finset.sdiff_subset j)
    rw [hh]
  intro j hj k hk h
  by_cases hcj : j ∈ closedN G S i
  · have hck : k ∈ closedN G S i := by
      rw [← hc _ hcj]
      exact (closed_mem G).mpr (Or.inr ⟨hk,h⟩)
    exact (hc _ hcj).trans (hc _ hck).symm
  have hj' : j ∈ restV G S i := Finset.mem_sdiff.mpr ⟨hj,hcj⟩
  have hk' := hr j hj' ((nb_mem G).mpr ⟨hk,h⟩)
  rw [he _ hj',he _ hk']
  exact ht j hj' k hk' h

theorem low_step {S : Finset V} {i : V} (h : maximumAt G S i) (hp : 0 < p) :
    low G S p ≤ low G (S.erase i) p + p*low G (restV G S i) p ∧
    (low G S p = low G (S.erase i) p + p*low G (restV G S i) p ↔ wholeClique G S i) := by
  obtain ⟨ha,hb⟩ := low_factor G h.1 p
  obtain ⟨hle,he⟩ := low_local G h hp
  obtain ⟨hr,hr'⟩ := low_remote G S i hp
  have hpos := remoteL_pos G S i hp
  have hc :
      low G S p ≤ low G (S.erase i) p+p*remoteL G S i p ↔
      rootL p (deg G S i+1)*beforeL G S i p ≤ afterL G S i p+p := by
    rw [ha,hb,mul_comm p,mul_left_comm,← mul_add]
    exact mul_le_mul_iff_right₀ hpos
  have hd :
      low G S p = low G (S.erase i) p+p*remoteL G S i p ↔
      rootL p (deg G S i+1)*beforeL G S i p = afterL G S i p+p := by
    rw [ha,hb,mul_comm p,mul_left_comm,← mul_add]
    exact mul_right_inj' hpos.ne'
  have h1 := hc.mpr hle
  have h2 := add_le_add_right (mul_le_mul_of_nonneg_left hr hp.le) (low G (S.erase i) p)
  refine ⟨h1.trans h2,?_⟩
  rw [whole_iff G h.1,← he,← hr',eq_comm (a := afterL G S i p + p),← hd]
  constructor
  · intro heq
    have e : remoteL G S i p = low G (restV G S i) p := by
      apply mul_left_cancel₀ hp.ne'
      linarith
    exact ⟨by rwa [e],e⟩
  rintro ⟨e,r⟩
  rwa [← r]

def claim_10 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (p : ℝ), 0 < p →
    ∀ w, maximumAt G S w →
    low G (S.erase w) p + p*low G (restV G S w) p ≥ low G S p

theorem prove_claim_10 : claim_10 := by
  intro V di G S p hp w hw
  exact (low_step G hw hp).1

theorem lower_all (S : Finset V) (hp : 0 < p) :
    low G S p ≤ indPoly G S p ∧ (indPoly G S p = low G S p ↔ cluster G S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S (deg G S) h
      obtain ⟨hl,he⟩ := low_step G (show maximumAt G S i from ⟨hi,hmax⟩) hp
      have he1 : S.erase i ⊂ S := Finset.erase_ssubset hi
      have he2 : restV G S i ⊂ S :=
        ⟨Finset.sdiff_subset,fun hle => (rest_lt G hi).not_ge (Finset.card_le_card hle)⟩
      obtain ⟨h1,h1'⟩ := ih (S.erase i) he1
      obtain ⟨h2,h2'⟩ := ih (restV G S i) he2
      rw [(prove_claim_9 V G S i hi).2]
      have h3 := mul_le_mul_of_nonneg_left h2 hp.le
      refine ⟨hl.trans (add_le_add h1 h3),?_,?_⟩
      · intro e
        apply restore_cluster G hi (he.mp (by linarith))
        apply h2'.mp
        apply mul_left_cancel₀ hp.ne'
        linarith
      intro hc
      rw [h1'.mpr (cluster_mono G he1.1 hc),h2'.mpr (cluster_mono G he2.1 hc)]
      exact (he.mpr (cluster_whole G hc hi)).symm
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [low,indPoly,part_empty,cluster]

noncomputable def cliqueG (n : ℕ) : SimpleGraph (Fin n) := ⊤

theorem clique_all (n : ℕ) : cluster (cliqueG n) univ := by
  have h (i : Fin n) : closedN (cliqueG n) univ i = univ := by
    ext j
    rw [closed_mem]
    simp [cliqueG,ne_eq,eq_comm (a := i)]
    tauto
  exact fun i _ j _ _ => (h i).trans (h j).symm

theorem clique_value (hp : 0 < p) (d : ℕ) :
    indPoly (cliqueG (d+1)) univ p = (d+1:ℝ)*p+1 := by
  rw [((lower_all _ _ hp).2.mpr (clique_all _)),low]
  have h (i : Fin (d+1)) : deg (cliqueG (d+1)) univ i = d := by
    have hh : nb (cliqueG (d+1)) univ i = univ.erase i := by
      ext j
      simp [nb_mem,cliqueG,ne_eq,eq_comm (a := i)]
    simp [deg,hh]
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simpa using rootL_pow hp (Nat.succ_pos d)

def cliqueDecomp (S : Finset V) (cond : Finset V → Prop) : Prop :=
  ∃ P : Finset (Finset V), P.biUnion id = S ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧
    ∀ B ∈ P, B.Nonempty ∧ cond B ∧ ∀ i ∈ B, closedN G S i = B

theorem cluster_iff (S : Finset V) (cond : Finset V → Prop) :
    cliqueDecomp G S cond ↔ cluster G S ∧ ∀ i ∈ S, cond (closedN G S i) := by
  constructor
  · rintro ⟨P,hp,_,hc⟩
    have h (i) (hi : i ∈ S) : closedN G S i ∈ P := by
      obtain ⟨B,hB,hb⟩ := Finset.mem_biUnion.mp (show i ∈ P.biUnion id by rwa [hp])
      rw [(hc B hB).2.2 _ hb]
      exact hB
    refine ⟨?_,fun i hi => (hc _ (h i hi)).2.1⟩
    exact fun i hi j hj ha => ((hc _ (h i hi)).2.2 j
      ((closed_mem G).mpr (.inr ⟨hj,ha⟩))).symm
  rintro ⟨hc,hs⟩
  refine ⟨S.image (closedN G S),?_,?_,?_⟩
  · ext i
    constructor
    · intro hi
      obtain ⟨B,hB,hb⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hB
      exact closed_sub G hj hb
    exact fun h => Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ h,Finset.mem_insert_self _ _⟩
  · intro B hB A hA hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.disjoint_left.mpr fun k hk hl => hn
      ((cluster_whole G hc hi _ hk).symm.trans (cluster_whole G hc hj _ hl))
  intro B hB
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hB
  exact ⟨⟨i,Finset.mem_insert_self _ _⟩,hs _ hi,cluster_whole G hc hi⟩

def claim_11 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : ℝ), 0 < p →
    let d := deg G univ
    let F := ∏ i, indPoly (cliqueG (d i+1)) univ p ^ (1/((d i:ℝ)+1))
    indPoly G univ p ≥ F ∧ F = ∏ i, (((d i:ℝ)+1)*p+1)^(1/((d i:ℝ)+1)) ∧
      (indPoly G univ p = F ↔ cliqueDecomp G univ (fun _ => True))

theorem prove_claim_11 : claim_11 := by
  intro V fi di G p hp d F
  have he : F = low G univ p := Finset.prod_congr rfl fun i _ => by
    rw [clique_value hp];rfl
  rw [he]
  obtain ⟨h1,h2⟩ := lower_all G univ hp
  exact ⟨h1,rfl,by simpa only [cluster_iff,and_true,implies_true] using h2⟩

def claim_12 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    let F := ∏ i, ((deg G univ i:ℝ)+2)^(1/((deg G univ i:ℝ)+1))
    (indep G univ:ℝ) ≥ F ∧ ((indep G univ:ℝ) = F ↔ cliqueDecomp G univ (fun _ => True))

theorem prove_claim_12 : claim_12 := by
  intro V fi di G F
  have he : F = low G univ 1 := by
    apply Finset.prod_congr rfl
    intro i _
    rw [rootL,mul_one,add_assoc,one_add_one_eq_two]
  obtain ⟨h1,h2⟩ := lower_all G univ one_pos
  rw [part_one] at h1 h2
  rw [he,cluster_iff]
  simpa using And.intro h1 h2

def regularOn (S : Finset V) (d : ℕ) := ∀ i ∈ S, deg G S i = d

def claim_13 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ), regularOn G univ d →
    let a := (Fintype.card V:ℝ)/(d+1)
    let F := (indep (cliqueG (d+1)) univ:ℝ)^a
    (indep G univ:ℝ) ≥ F ∧ F = ((d:ℝ)+2)^a ∧
    ((indep G univ:ℝ) = F ↔ cliqueDecomp G univ (fun B => B.card = d+1))

theorem prove_claim_13 : claim_13 := by
  intro V fi di G d h a F
  have e : F = ((d:ℝ)+2)^a := by
    unfold F
    rw [← part_one,clique_value one_pos,mul_one,add_assoc,one_add_one_eq_two]
  have h' : ∀ i, deg G univ i = d := fun i => h i (Finset.mem_univ i)
  have he : low G univ 1 = ((d:ℝ)+2)^a := by
    simp only [low,rootL,h',Finset.prod_const,Finset.card_univ,mul_one,add_assoc,one_add_one_eq_two]
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    unfold a;ring
  obtain ⟨h1,h2⟩ := lower_all G univ one_pos
  rw [part_one,he] at h1 h2
  rw [e]
  exact ⟨h1,rfl,by simpa [cluster_iff,closed_card,h'] using h2⟩

noncomputable def layer2 (S : Finset V) (w : V) :=
  (restV G S w).filter fun u => ∃ v ∈ nb G S w, G.Adj u v

theorem layer2_mem {S : Finset V} {w u : V} : u ∈ layer2 G S w ↔
    u ∈ restV G S w ∧ ∃ v ∈ nb G S w, G.Adj u v := Finset.mem_filter

theorem layer2_sub (S : Finset V) (w : V) : layer2 G S w ⊆ restV G S w :=
  Finset.filter_subset _ _

theorem far_nb {S : Finset V} {w u : V}
    (hu : u ∈ restV G S w) (hn : u ∉ layer2 G S w) :
    nb G (restV G S w) u = nb G S u := by
  refine Finset.Subset.antisymm (nb_mono G Finset.sdiff_subset _) ?_
  intro v hv
  obtain ⟨hs,ha⟩ := (nb_mem G).mp hv
  refine (nb_mem G).mpr ⟨(rest_mem G).mpr ⟨hs,?_,?_⟩,ha⟩
  · rintro rfl
    exact ((rest_mem G).mp hu).2.2 ha.symm
  exact fun h => hn ((layer2_mem G).mpr ⟨hu,v,(nb_mem G).mpr ⟨hs,h⟩,ha⟩)

theorem low_rest_factor (S : Finset V) (w : V) (p : ℝ) :
    low G (restV G S w) p =
      (∏ u ∈ layer2 G S w, rootL p (deg G (restV G S w) u+1)) *
      (∏ u ∈ restV G S w \ layer2 G S w, rootL p (deg G S u+1)) := by
  rw [low,← Finset.prod_sdiff (layer2_sub G S w),mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro u hu
  obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hu
  rw [deg,far_nb G h hn,deg]

def claim_14 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.Connected →
    ∀ (w : V) (p : ℝ), maximumAt G univ w → 0 < p →
      let R := restV G univ w
      let B := layer2 G univ w
      p*indPoly G R p = p*(∏ u ∈ B, rootL p (deg G R u+1)) *
        ∏ u ∈ R \ B, rootL p (deg G univ u+1)

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  let C := SimpleGraph.cycleGraph 6
  have ha (i j : Fin 6) : C.Adj i j ↔ i-j=1 ∨ j-i=1 := SimpleGraph.cycleGraph_adj (n := 4)
  have hd (i : Fin 6) : deg C univ i = 2 := by
    have he : nb C univ i = univ.filter (fun j : Fin 6 => i-j=1 ∨ j-i=1) := by
      ext j
      simp [nb_mem,ha]
    rw [deg,he]
    fin_cases i <;> decide
  have hm : maximumAt C univ 0 := ⟨mem_univ _,by simp [hd]⟩
  have he := h _ C (SimpleGraph.connected_cycleGraph_add_one (n := 5)) 0 1 hm one_pos
  have hh : indPoly C (restV C univ 0) 1 = low C (restV C univ 0) 1 := by
    rw [low_rest_factor]
    simpa only [one_mul] using he
  have hc := (lower_all C _ one_pos).2.mp hh
  have hu : (2:Fin 6) ∈ restV C univ 0 := by rw [rest_mem,ha];decide
  have hv : (3:Fin 6) ∈ restV C univ 0 := by rw [rest_mem,ha];decide
  have hw : (4:Fin 6) ∈ restV C univ 0 := by rw [rest_mem,ha];decide
  have hl : (4:Fin 6) ∈ closedN C (restV C univ 0) 2 := by
    rw [hc 2 hu 3 hv (by rw [ha];decide),closed_mem]
    exact .inr ⟨hw,by rw [ha];decide⟩
  rw [closed_mem,ha] at hl
  exact (by decide : ¬((4:Fin 6) = 2 ∨ (2:Fin 6)-4=1 ∨ (4:Fin 6)-2=1)) (hl.imp id And.right)

def claim_15 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.Connected →
    ∀ (w : V) (p : ℝ), maximumAt G univ w → 0 < p →
      afterL G univ w p +
      p*(∏ u ∈ layer2 G univ w, rootL p (deg G (restV G univ w) u+1)/rootL p (deg G univ u+1)) ≥
        rootL p (deg G univ w+1) * afterL G univ w p

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  let C := cliqueG 2
  have hd (i : Fin 2) : deg C univ i = 1 := by
    have he : nb C univ i = univ.erase i := by
      ext j
      simp [C,nb_mem,cliqueG,ne_eq,eq_comm (a := i)]
    simp [deg,he]
  have hr : restV C univ 0 = ∅ := by
    ext j
    simp [C,rest_mem,cliqueG,ne_eq,eq_comm (a := j)]
  have hz : layer2 C univ 0 = ∅ := by simp [layer2,hr]
  have hm : maximumAt C univ 0 := ⟨mem_univ _,by simp [hd]⟩
  have he := h _ C SimpleGraph.connected_top 0 1 hm one_pos
  have hu : afterL C univ 0 1 = 2 := by
    simp only [afterL,hd,Finset.prod_const,show (nb C univ 0).card = 1 from hd _,pow_one]
    norm_num [rootL]
  rw [hu,hz,Finset.prod_empty,hd] at he
  have h2 := rootL_pow one_pos (show 0 < 2 by decide)
  have h3 := rootL_pos one_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at h2 he
  nlinarith

noncomputable def remXY (x y : ℝ) :=
  x*log x+y*log y+x*y/(x+y-1)*log x*log y-(x+y-1)*log (x+y-1)

noncomputable def qraw (d x : ℝ) := d+x*log x
noncomputable def balance (c t : ℝ) := qraw (2*c-1) (c-t) * qraw (2*c-1) (c+t)
noncomputable def gammaL (c t : ℝ) :=
  (c-t-1)*log (c+t)-(c+t-1)*log (c-t)
noncomputable def balSlope (c t : ℝ) :=
  gammaL c t - 2*t*log (c+t)*log (c-t)

theorem gamma_nonpos {c t : ℝ} (ht : 0 ≤ t) (hc : t ≤ c-1) : gammaL c t ≤ 0 := by
  have h (x y : ℝ) (hx : 1 ≤ x) (hy : x ≤ y) : (x-1)*log y ≤ (y-1)*log x := by
    by_cases he : x = 1
    · simp [he]
    have hx' : 0 < x-1 := sub_pos.mpr (lt_of_le_of_ne hx (Ne.symm he))
    have hy' : 0 < y-1 := by linarith
    have ha := (rootL_anti one_pos).antitoneOn (show x-1 ∈ Ioi (0:ℝ) from hx')
      (show y-1 ∈ Ioi (0:ℝ) from hy') (sub_le_sub_right hy 1)
    have hl := Real.log_le_log (rootL_pos one_pos hy') ha
    simp only [rootL,mul_one,sub_add_cancel,Real.log_rpow (show 0 < x by linarith),
      Real.log_rpow (show 0 < y by linarith)] at hl
    field_simp at hl
    linarith
  exact sub_nonpos.mpr (h _ _ (by linarith) (by linarith))

theorem balSlope_nonpos {c t : ℝ} (ht : 0 ≤ t) (hc : t ≤ c-1) : balSlope c t ≤ 0 :=
  sub_nonpos.mpr ((gamma_nonpos ht hc).trans
    (mul_nonneg (mul_nonneg (by positivity) (log_nonneg (by linarith))) (log_nonneg (by linarith))))

theorem qraw_deriv (d : ℝ) (hx : 0 < x) :
    HasDerivAt (qraw d) (log x+1) x := by
  have h := ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')).const_add d
  convert h using 1
  · rfl
  field_simp

theorem balance_deriv {c t : ℝ} (ht : 0 ≤ t) (hc : t ≤ c-1) :
    HasDerivAt (balance c) (balSlope c t) t := by
  have h := ((qraw_deriv (2*c-1) (show 0 < c-t by linarith)).comp t
    ((hasDerivAt_id' t).const_sub c)).mul
    ((qraw_deriv (2*c-1) (show 0 < c+t by linarith)).comp t ((hasDerivAt_id' t).const_add c))
  convert h using 1
  · rfl
  simp only [balSlope,gammaL,qraw,Function.comp_apply]
  ring

theorem balance_anti (c : ℝ) : AntitoneOn (balance c) (Icc 0 (c-1)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun _ ht => (balance_deriv ht.1 ht.2).continuousAt.continuousWithinAt
  · intro t ht
    have h := interior_subset ht
    exact (balance_deriv h.1 h.2).differentiableAt.differentiableWithinAt
  intro t ht
  have h := interior_subset ht
  rw [(balance_deriv h.1 h.2).deriv]
  exact balSlope_nonpos h.1 h.2

theorem remXY_nonneg (hx : 1 ≤ x) (hy : 1 ≤ y) : 0 ≤ remXY x y := by
  wlog h : x ≤ y generalizing x y
  · have hh := this hy hx (le_of_not_ge h)
    rwa [show remXY x y = remXY y x by unfold remXY;rw [add_comm x y];ring]
  let c := (x+y)/2
  let a := (y-x)/2
  have hc : 1 ≤ c := by unfold c;linarith
  have ha : a ∈ Icc 0 (c-1) := by unfold c a;constructor <;> linarith
  have hh := balance_anti c ha (show c-1 ∈ Icc 0 (c-1) from ⟨by linarith,le_rfl⟩) ha.2
  have hd : 0 < x+y-1 := by linarith
  rw [balance,balance,show c-a=x by unfold c a;ring,show c+a=y by unfold c a;ring,
    show c-(c-1) = 1 by ring,show c+(c-1) = x+y-1 by unfold c;ring,
    show 2*c-1=x+y-1 by unfold c;ring] at hh
  simp only [qraw,log_one,mul_zero,add_zero] at hh
  apply le_of_mul_le_mul_left _ hd
  rw [mul_zero]
  have he : (x+y-1)*remXY x y =
      (x+y-1+x*log x)*(x+y-1+y*log y) - (x+y-1)*(x+y-1+(x+y-1)*log (x+y-1)) := by
    unfold remXY
    field_simp
    ring
  rw [he]
  exact sub_nonneg.mpr hh

def claim_16 : Prop :=
  ∀ x y : ℝ, 1 ≤ x → 1 ≤ y →
    let q := fun t => 1+t/(x+y-1)*log t
    0 ≤ remXY x y ∧ (0 ≤ remXY x y ↔ q 1*q (x+y-1) ≤ q x*q y)

theorem prove_claim_16 : claim_16 := by
  intro x y hx hy q
  have hd : 0 < x+y-1 := by linarith
  have h := remXY_nonneg hx hy
  have he : q x*q y-q 1*q (x+y-1) = remXY x y/(x+y-1) := by
    unfold q remXY
    rw [log_one]
    field_simp
    ring
  exact ⟨h,iff_of_true h (sub_nonneg.mp (he.symm ▸ div_nonneg h hd.le))⟩

noncomputable def mix (p q x y : ℝ) := (1+q)^y+(1+p)^x-1
noncomputable def edgeVal (p q x y : ℝ) := (mix p q x y)^(1/(y*x))
noncomputable def phi (p q x y : ℝ) := (1/(y*x))*log (mix p q x y)
noncomputable def slopeX (p q x y : ℝ) :=
  (1+p)^x*log (1+p)/(y*x*mix p q x y) - log (mix p q x y)/(y*x^2)

theorem mass_ge (hp : 0 ≤ p) (hx : 0 ≤ x) : 1 ≤ (1+p)^x :=
  Real.one_le_rpow (by linarith) hx

theorem mix_ge (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 ≤ mix p q x y := by unfold mix;linarith [mass_ge hp hx,mass_ge hq hy]

theorem mix_pos (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < mix p q x y := one_pos.trans_le (mix_ge hp hq hx hy)

theorem edgeVal_pos (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < edgeVal p q x y := Real.rpow_pos_of_pos (mix_pos hp hq hx hy) _

theorem log_edge (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    log (edgeVal p q x y) = phi p q x y := Real.log_rpow (mix_pos hp hq hx hy) _

theorem phi_slope (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun z => phi p q z y) (slopeX p q x y) x := by
  have h := (((hasDerivAt_id' x).const_rpow (show 0 < 1+p by positivity)).const_add
    ((1+q)^y)).sub_const 1
  have hM := mix_pos hp hq hx.le hy.le
  have hh := ((hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_id' x).const_mul y)
    (by positivity)).mul (h.log hM.ne')
  convert hh using 1
  · rfl
  unfold slopeX mix
  unfold mix at hM
  field_simp
  ring

theorem slopeX_deriv (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (slopeX p q x) (-remXY ((1+p)^x) ((1+q)^y)/(x^2*y^2*mix p q x y)) y := by
  have h := (((hasDerivAt_id' y).const_rpow (show 0 < 1+q by positivity)).add_const
    ((1+p)^x)).sub_const 1
  have hM := mix_pos hp hq hx.le hy.le
  have hd := ((hasDerivAt_const y ((1+p)^x*log (1+p))).fun_div
    (((hasDerivAt_id' y).mul_const x).mul h)
      (show y*x*mix p q x y ≠ 0 from by positivity)).fun_sub
    ((h.log hM.ne').fun_div ((hasDerivAt_id' y).mul_const (x^2)) (by positivity))
  convert hd using 1
  · rfl
  rw [remXY,Real.log_rpow (show 0 < 1+p by positivity),Real.log_rpow (show 0 < 1+q by positivity),
    add_comm ((1+p)^x) ((1+q)^y)]
  simp only [Pi.mul_apply]
  unfold mix at hM ⊢
  field_simp
  ring

theorem slopeX_anti (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 < x) :
    AntitoneOn (slopeX p q x) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun _ ht => (slopeX_deriv hp hq hx ht).continuousAt.continuousWithinAt
  · exact fun _ ht => (slopeX_deriv hp hq hx (interior_subset ht)).differentiableAt.differentiableWithinAt
  intro t ht
  have ht0 : 0 < t := interior_subset ht
  rw [(slopeX_deriv hp hq hx ht0).deriv]
  have hM := mix_pos hp hq hx.le ht0.le
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (remXY_nonneg (mass_ge hp hx.le) (mass_ge hq ht0.le))) (by positivity)

def claim_17 : Prop :=
  ∀ a b p q : ℝ, 0 < a → a ≤ b → 0 ≤ p → 0 ≤ q →
    MonotoneOn (fun t => edgeVal p q t a / edgeVal p q t b) (Ioi 0)

theorem prove_claim_17 : claim_17 := by
  intro a b p q ha hab hp hq
  have hb := ha.trans_le hab
  let f := fun x => phi p q x a - phi p q x b
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (slopeX p q x a - slopeX p q x b) x :=
    (phi_slope hp hq hx ha).fun_sub (phi_slope hp hq hx hb)
  have hm : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun _ h => (hd _ h).continuousAt.continuousWithinAt
    · exact fun _ h => (hd _ (interior_subset h)).differentiableAt.differentiableWithinAt
    intro t ht
    have ht0 : 0 < t := interior_subset ht
    rw [(hd t ht0).deriv]
    exact sub_nonneg.mpr (slopeX_anti hp hq ht0 ha hb hab)
  intro x hx y hy hxy
  have hx' : 0 ≤ x := (show 0 < x from hx).le
  have hy' : 0 ≤ y := (show 0 < y from hy).le
  have hpos (t : ℝ) (ht : 0 ≤ t) :=
    div_pos (edgeVal_pos hp hq ht ha.le) (edgeVal_pos hp hq ht hb.le)
  apply (Real.log_le_log_iff (hpos _ hx') (hpos _ hy')).mp
  rw [Real.log_div (edgeVal_pos hp hq hx' ha.le).ne' (edgeVal_pos hp hq hx' hb.le).ne',
    Real.log_div (edgeVal_pos hp hq hy' ha.le).ne' (edgeVal_pos hp hq hy' hb.le).ne',
    log_edge hp hq hx' ha.le,log_edge hp hq hx' hb.le,log_edge hp hq hy' ha.le,
    log_edge hp hq hy' hb.le]
  exact hm hx hy hxy

theorem edge_symm (p q x y : ℝ) : edgeVal p q x y = edgeVal q p y x := by
  rw [edgeVal,edgeVal,mix,mix,add_comm ((1+q)^y),mul_comm y x]

def claim_18 : Prop :=
  ∀ p q x a b : ℝ, 0 ≤ p → 0 ≤ q → 0 < a → a ≤ b → 0 < x →
    deriv (fun z => log (edgeVal p q z a / edgeVal p q z b)) x =
      slopeX p q x a - slopeX p q x b ∧
    AntitoneOn (slopeX p q x) (Ioi 0)

theorem prove_claim_18 : claim_18 := by
  intro p q x a b hp hq ha hab hx
  have hb := ha.trans_le hab
  refine ⟨HasDerivAt.deriv ?_,slopeX_anti hp hq hx⟩
  apply ((phi_slope hp hq hx ha).fun_sub (phi_slope hp hq hx hb)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with t ht
  rw [Real.log_div (edgeVal_pos hp hq ht.le ha.le).ne' (edgeVal_pos hp hq ht.le hb.le).ne',
    log_edge hp hq ht.le ha.le,log_edge hp hq ht.le hb.le]

noncomputable def gammaSlope (c t : ℝ) :=
  -log (c+t)+(c-t-1)/(c+t)-log (c-t)+(c+t-1)/(c-t)

theorem gamma_deriv {c t : ℝ} (hu : 0 < c-t) (hv : 0 < c+t) :
    HasDerivAt (gammaL c) (gammaSlope c t) t := by
  have h := (hasDerivAt_id' t).const_sub c
  have h' := (hasDerivAt_id' t).const_add c
  have hd := ((h.sub_const 1).mul (h'.log hv.ne')).fun_sub ((h'.sub_const 1).mul (h.log hu.ne'))
  convert hd using 1
  · rfl
  rw [gammaSlope]
  ring

theorem gammaSlope_deriv {c t : ℝ} (hu : 0 < c-t) (hv : 0 < c+t) :
    HasDerivAt (gammaSlope c) (2*t*(5*c^2-t^2-2*c)/((c+t)^2*(c-t)^2)) t := by
  have h := (hasDerivAt_id' t).const_sub c
  have h' := (hasDerivAt_id' t).const_add c
  have hd := ((((h'.log hv.ne').neg).add ((h.sub_const 1).fun_div h' hv.ne')).sub
    (h.log hu.ne')).add ((h'.sub_const 1).fun_div h hu.ne')
  convert hd using 1
  · rfl
  field_simp
  ring

def claim_19 : Prop :=
  ∀ c : ℝ, 1 ≤ c → gammaL c 0 = 0 ∧ gammaL c (c-1) = 0 ∧
    (∀ t ∈ Icc 0 (c-1), gammaL c t ≤ 0 ∧ balSlope c t ≤ gammaL c t ∧
      deriv (fun x => log (1+(c-x)/(2*c-1)*log (c-x))+
        log (1+(c+x)/(2*c-1)*log (c+x))) t = balSlope c t / balance c t ∧
      0 < balance c t) ∧
    ∀ t ∈ Ioc 0 (c-1), deriv^[2] (gammaL c) t = 2*t*(5*c^2-t^2-2*c)/((c+t)^2*(c-t)^2) ∧
      0 < 2*t*(5*c^2-t^2-2*c)/((c+t)^2*(c-t)^2)

theorem prove_claim_19 : claim_19 := by
  intro c hc
  refine ⟨by simp [gammaL],by simp [gammaL,show c-(c-1)=1 by ring],?_,?_⟩
  · intro t ht
    have h1 := ht.1
    have h2 := ht.2
    have hd : 0 < 2*c-1 := by linarith
    have hu : 1 ≤ c-t := by linarith
    have hv : 1 ≤ c+t := by linarith
    have he (x : ℝ) (hx : 1 ≤ x) : 0 < qraw (2*c-1) x :=
      add_pos_of_pos_of_nonneg hd (mul_nonneg (by linarith) (log_nonneg hx))
    have hb := mul_pos (he _ hu) (he _ hv)
    refine ⟨gamma_nonpos h1 h2,sub_le_self _ (mul_nonneg
      (mul_nonneg (by positivity) (log_nonneg hv)) (log_nonneg hu)),?_,hb⟩
    have h := (((balance_deriv h1 h2).log hb.ne').sub_const (2*log (2*c-1)))
    apply HasDerivAt.deriv
    apply h.congr_of_eventuallyEq
    have hpu := he _ hu
    have hpv := he _ hv
    have hup := ((qraw_deriv (2*c-1) (one_pos.trans_le hu)).comp t ((hasDerivAt_id' t).const_sub c))
    have hvp := ((qraw_deriv (2*c-1) (one_pos.trans_le hv)).comp t ((hasDerivAt_id' t).const_add c))
    filter_upwards [hup.continuousAt.eventually (lt_mem_nhds hpu),
      hvp.continuousAt.eventually (lt_mem_nhds hpv)] with x hxu hxv
    have hq (z : ℝ) : 1+z/(2*c-1)*log z = qraw (2*c-1) z/(2*c-1) := by
      unfold qraw;field_simp
    simp only [Function.comp_apply] at hxu hxv
    rw [hq,hq,Real.log_div hxu.ne' hd.ne',Real.log_div hxv.ne' hd.ne',balance,
      Real.log_mul hxu.ne' hxv.ne']
    ring
  intro t ht
  have hp := ht.1
  have hq := ht.2
  have hu : 0 < c-t := by linarith
  have hv : 0 < c+t := by linarith
  constructor
  · rw [Function.iterate_succ_apply',Function.iterate_one]
    apply HasDerivAt.deriv
    apply (gammaSlope_deriv hu hv).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp,gt_mem_nhds (show t < c by linarith)] with x h1 h2
    exact (gamma_deriv (by linarith) (by linarith)).deriv
  have : 0 < 5*c^2-t^2-2*c := by nlinarith
  positivity

variable {a b d t : ℝ}

noncomputable def softL (b x : ℝ) := log (exp x+b)

theorem softL_deriv (hb : 0 < b) (x : ℝ) :
    HasDerivAt (softL b) (exp x/(exp x+b)) x :=
  ((Real.hasDerivAt_exp x).add_const b).log (by dsimp;positivity)

theorem softL_strict (hb : 0 < b) : StrictConvexOn ℝ Set.univ (softL b) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_univ)
    (fun x _ => (softL_deriv hb x).continuousAt.continuousWithinAt)
  intro x _ y _ h
  rw [(softL_deriv hb x).deriv,(softL_deriv hb y).deriv,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right (exp_lt_exp.mpr h) hb]

theorem softL_jensen (ha : 1 < a) (hd : 1 < d) (hb : 0 < b) :
    log (a*d)*log (a+b) < log a*log (a*d+b)+log d*log (1+b) := by
  have ha' : 0 < a := by linarith
  have hd' : 0 < d := by linarith
  have hl := log_pos ha
  have hld := log_pos hd
  have hp : 0 < log (a*d) := by rw [Real.log_mul ha'.ne' hd'.ne']; positivity
  have h := (softL_strict hb).2 (Set.mem_univ (log (a*d))) (Set.mem_univ 0) hp.ne'
    (div_pos hl hp) (div_pos hld hp) (by rw [← add_div,← Real.log_mul ha'.ne' hd'.ne',div_self hp.ne'])
  simp only [smul_eq_mul,mul_zero,add_zero,div_mul_cancel₀ _ hp.ne',softL,exp_log ha',
    exp_log (mul_pos ha' hd'),exp_zero] at h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,lt_div_iff₀ hp] at h
  rwa [mul_comm (log (a*d))]

noncomputable def gapA (a d b : ℝ) := (a*d+b)*log (a*d+b)*log a+
    (1+b)*log (1+b)*log d-(a+b)*log (a+b)*log (a*d)-(a*d-a)*log (a*d)*log a

theorem gapA_deriv (ha : 1 < a) (hd : 1 < d) (hb : 0 ≤ b) :
    HasDerivAt (gapA a d) (log a*log (a*d+b)+log d*log (1+b)-log (a*d)*log (a+b)) b := by
  have h (x : ℝ) (hx : 0 < x) := ((hasDerivAt_id' b).const_add x).mul
    (((hasDerivAt_id' b).const_add x).log (by dsimp;positivity))
  have hp : 0 < a := by linarith
  have hq : 0 < d := by linarith
  convert ((((h (a*d) (by positivity)).mul_const (log a)).add
    ((h 1 one_pos).mul_const (log d))).sub ((h a hp).mul_const (log (a*d)))).sub_const
      ((a*d-a)*log (a*d)*log a) using 1
  · rfl
  simp only [one_mul,mul_one_div_cancel (by positivity : a*d+b ≠ 0),
    mul_one_div_cancel (by positivity : 1+b ≠ 0),mul_one_div_cancel (by positivity : a+b ≠ 0),
    Real.log_mul hp.ne' hq.ne']
  ring

theorem gapA_mono (ha : 1 < a) (hd : 1 < d) : StrictMonoOn (gapA a d) (Ici 0) := by
  have hm : StrictMonoOn (gapA a d) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x hx => (gapA_deriv ha hd hx).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro x hx
    rw [(gapA_deriv ha hd (le_of_lt hx)).deriv]
    exact sub_pos.mpr (softL_jensen ha hd hx)
  exact hm

theorem gapA_pos (ha : 1 < a) (hd : 1 < d) (hb : 0 < b) : 0 < gapA a d b := by
  have eq0 : gapA a d 0 = 0 := by simp [gapA];ring
  rw [← eq0]
  exact gapA_mono ha hd (Set.mem_Ici.mpr le_rfl) hb.le hb

def claim_20 : Prop :=
  ∀ a d : ℝ, 1 < a → 1 < d → gapA a d 0 = 0 ∧ StrictMonoOn (gapA a d) (Ici 0) ∧
    ∀ b : ℝ, 0 < b → StrictConvexOn ℝ Set.univ (softL b) ∧
    log (a*d)*log (a+b) < log a*log (a*d+b)+log d*log (1+b) ∧
    log (a+b) ≤ log a/(log a+log d)*log (a*d+b)+log d/(log a+log d)*(1+b) ∧
    (a+b)*log (a*d)*log (a+b)+(a*d-a)*log (a*d)*log a <
    (a*d+b)*log (a*d+b)*log a+(1+b)*log (1+b)*log d

theorem prove_claim_20 : claim_20 := by
  intro a d ha hd
  refine ⟨by simp [gapA];ring,gapA_mono ha hd,?_⟩
  intro b hb
  have h := gapA_pos ha hd hb
  unfold gapA at h
  have h1 := softL_jensen ha hd hb
  refine ⟨softL_strict hb,h1,?_,by linarith⟩
  rw [Real.log_mul (by linarith : a ≠ 0) (by linarith : d ≠ 0)] at h1
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
    le_div_iff₀ (add_pos (log_pos ha) (log_pos hd))]
  linarith [mul_le_mul_of_nonneg_left (log_le_self (by linarith : 0 ≤ 1+b)) (log_pos hd).le]

noncomputable def shiftRate (b x : ℝ) := (x+b)*log ((x+b)/x)

theorem shiftRate_deriv (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (shiftRate b) (log (1+b/x)-b/x) x := by
  have h := (hasDerivAt_id' x).add_const b
  have h1 := (h.div (hasDerivAt_id' x) hx.ne').log (by dsimp;positivity)
  convert h.mul h1 using 1
  · rfl
  simp only [Pi.div_apply]
  rw [show 1+b/x = (x+b)/x by field_simp]
  field_simp
  ring

def claim_21 : Prop :=
  ∀ b : ℝ, 0 < b → (∀ x : ℝ, 0 < x →
    deriv (shiftRate b) x = log (1+b/x)-b/x ∧ log (1+b/x)-b/x ≤ 0) ∧
    StrictAntiOn (shiftRate b) (Ioi 0) ∧
    ∀ x : ℝ, 1 < x → log ((x+b)/x)*(x+b) ≤ log (b+1)*(b+1)

theorem prove_claim_21 : claim_21 := by
  intro b hb
  have hn (x : ℝ) (hx : 0 < x) : log (1+b/x)-b/x < 0 := by
    have ht := div_pos hb hx
    linarith [log_lt_sub_one_of_pos (by positivity : 0 < 1+b/x) (by linarith)]
  have hm : StrictAntiOn (shiftRate b) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    · exact fun x hx => (shiftRate_deriv hb hx).continuousAt.continuousWithinAt
    intro x hx
    have hp : 0 < x := interior_subset hx
    rw [(shiftRate_deriv hb hp).deriv]
    exact hn x hp
  refine ⟨fun x hx => ⟨(shiftRate_deriv hb hx).deriv,(hn x hx).le⟩,hm,?_⟩
  intro x hx
  have hz := hm (show 1 ∈ Ioi (0:ℝ) from (one_pos : (0:ℝ) < 1)) (show 0 < x by linarith) hx
  simp only [shiftRate,div_one,add_comm (1:ℝ) b] at hz
  linarith

noncomputable def rateA (a b d : ℝ) := (a*d+b)/(a*d)
noncomputable def initA (d : ℝ) := (d-1)/d
noncomputable def weightA (a d : ℝ) := log d/log a
noncomputable def constA (a b d : ℝ) := log ((a+b)/(a*d+b))+weightA a d*log (a+b)
noncomputable def costA (a b d : ℝ) := weightA a d*log (b+1)
noncomputable def denA (a b t : ℝ) := (b+1)^t+a-1
noncomputable def scaleA (a b d t : ℝ) := rateA a b d^t-initA d
noncomputable def slopeA (a b d t : ℝ) := constA a b d-costA a b d*((b+1)^t/denA a b t)-
    log (rateA a b d)*initA d/scaleA a b d t
noncomputable def scaledA (a b d t : ℝ) := scaleA a b d t*
    (constA a b d-costA a b d*((b+1)^t/denA a b t))-log (rateA a b d)*initA d

theorem rateA_gt (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) : 1 < rateA a b d := by
  rw [rateA,lt_div_iff₀ (by positivity)]
  linarith

theorem initA_bounds (hd : 1 < d) : 0 < initA d ∧ initA d < 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_iff₀ (by linarith : 0 < d)).mpr (by linarith)⟩

theorem costA_pos (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) : 0 < costA a b d :=
  mul_pos (div_pos (log_pos hd) (log_pos ha)) (log_pos (by linarith))

theorem denA_pos (ha : 1 < a) (hb : 0 < b) (t : ℝ) : 0 < denA a b t := by
  unfold denA
  linarith [Real.rpow_pos_of_pos (by linarith : 0 < b+1) t]

theorem scaleA_pos (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) : 0 < scaleA a b d t :=
  sub_pos.mpr ((initA_bounds hd).2.trans_le (Real.one_le_rpow (rateA_gt ha hb hd).le (by linarith)))

theorem constA_lt (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) : constA a b d < costA a b d := by
  have h := softL_jensen ha hd hb
  rw [Real.log_mul (by positivity : a ≠ 0) (by positivity : d ≠ 0),add_comm (1:ℝ) b] at h
  have hla := log_pos ha
  unfold constA costA weightA
  rw [Real.log_div (by positivity) (by positivity)]
  field_simp
  linarith

theorem scaleA_one (ha : 1 < a) (hd : 1 < d) : scaleA a b d 1 = (a+b)/(a*d) := by
  rw [scaleA,Real.rpow_one,rateA,initA]
  field_simp
  ring

theorem denA_one : denA a b 1 = a+b := by rw [denA,Real.rpow_one];ring

theorem slopeA_one (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) :
    slopeA a b d 1 = -gapA a d b/((a+b)*log a) := by
  rw [slopeA,Real.rpow_one,denA_one,scaleA_one ha hd,constA,costA,weightA,rateA,
    initA,gapA,Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity : a ≠ 0) (by positivity : d ≠ 0),add_comm (1:ℝ) b]
  have h := log_pos ha
  field_simp
  ring

theorem rateA_comp_one (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) :
    log (rateA a b d)*(1+(a-1)/(b+1)) ≤ log (b+1)*(1-initA d/rateA a b d) := by
  have hx : 1 < a*d := one_lt_mul_of_lt_of_le ha hd.le
  have h := (prove_claim_21 b hb).2.2 (a*d) hx
  rw [rateA,initA,show 1+(a-1)/(b+1) = (a+b)/(b+1) by field_simp;ring,
    show 1-(d-1)/d/((a*d+b)/(a*d)) = (a+b)/(a*d+b) by field_simp;ring]
  field_simp
  linarith

theorem rateA_comp (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    log (rateA a b d)*(1+(a-1)/(b+1)^t) ≤ log (b+1)*(1-initA d/rateA a b d^t) := by
  have hr := rateA_gt ha hb hd
  have hB : 1 < b+1 := by linarith
  calc
    _ ≤ log (rateA a b d)*(1+(a-1)/(b+1)) := by
      gcongr
      · exact (log_pos hr).le
      · exact Real.self_le_rpow_of_one_le hB.le ht
    _ ≤ _ := by
      apply (rateA_comp_one ha hb hd).trans
      have hi := (initA_bounds hd).1
      have hj := log_pos hB
      gcongr
      exact Real.self_le_rpow_of_one_le hr.le ht

theorem denA_deriv (hb : 0 < b) (a t : ℝ) :
    HasDerivAt (denA a b) (log (b+1)*(b+1)^t) t := by
  convert (((hasDerivAt_id' t).const_rpow
    (by linarith : 0 < b+1)).add_const a).sub_const 1 using 1
  · rfl
  simp

theorem scaleA_deriv (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (t : ℝ) :
    HasDerivAt (scaleA a b d) (log (rateA a b d)*rateA a b d^t) t := by
  have hp := one_pos.trans (rateA_gt ha hb hd)
  convert ((hasDerivAt_id' t).const_rpow hp).sub_const (initA d) using 1
  · rfl
  simp

noncomputable def scaledSlope (a b d t : ℝ) :=
  log (rateA a b d)*rateA a b d^t*(constA a b d-costA a b d*((b+1)^t/denA a b t))-
    scaleA a b d t*costA a b d*log (b+1)*(a-1)*(b+1)^t/denA a b t^2

theorem scaledA_deriv (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (t : ℝ) :
    HasDerivAt (scaledA a b d) (scaledSlope a b d t) t := by
  have hn := denA_pos ha hb t
  have hg : HasDerivAt (fun x => (b+1)^x/denA a b x)
      (log (b+1)*(a-1)*(b+1)^t/denA a b t^2) t := by
    convert ((hasDerivAt_id' t).const_rpow (by linarith : 0 < b+1)).div
      (denA_deriv hb a t) hn.ne' using 1
    unfold denA
    ring
  convert ((scaleA_deriv ha hb hd t).mul ((hg.const_mul
    (costA a b d)).const_sub (constA a b d))).sub_const (log (rateA a b d)*initA d) using 1
  · rfl
  unfold scaledSlope
  ring

theorem scaledSlope_nonpos_aux {R U c e L Z : ℝ} (hR : 0 < R) (hU : 0 < U)
    (ha : 1 < a) (hL : 0 < L) (hc : 0 < c) (hz : Z ≤ c)
    (hc2 : L*(1+(a-1)/U) ≤ e*(1-x/R)) :
    L*R*(Z-c*(U/(U+a-1)))-(R-x)*c*e*(a-1)*U/(U+a-1)^2 ≤ 0 := by
  have hn : 0 < U+a-1 := by linarith
  have he : L*R*(U+a-1) ≤ e*(R-x)*U := by
    field_simp at hc2
    linarith
  have h := mul_le_mul_of_nonneg_right he (show 0 ≤ a-1 by positivity)
  rw [sub_nonpos]
  calc
    _ ≤ L*R*(c-c*(U/(U+a-1))) := by gcongr
    _ ≤ _ := by
      field_simp
      linarith

theorem scaledSlope_nonpos (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    scaledSlope a b d t ≤ 0 := by
  have hr := rateA_gt ha hb hd
  exact scaledSlope_nonpos_aux (Real.rpow_pos_of_pos (one_pos.trans hr) _)
    (by positivity) ha (log_pos hr) (costA_pos ha hb hd) (constA_lt ha hb hd).le (rateA_comp ha hb hd ht)

theorem scaledA_eq (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    scaledA a b d t = scaleA a b d t*slopeA a b d t := by
  unfold scaledA slopeA
  have hm := scaleA_pos ha hb hd ht
  field_simp

theorem scaledA_anti (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) :
    AntitoneOn (scaledA a b d) (Ici 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x _ => (scaledA_deriv ha hb hd x).continuousAt.continuousWithinAt
  · exact fun x _ => (scaledA_deriv ha hb hd x).differentiableAt.differentiableWithinAt
  intro x hx
  rw [(scaledA_deriv ha hb hd x).deriv]
  exact scaledSlope_nonpos ha hb hd (interior_subset hx)

theorem slopeA_neg (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    slopeA a b d t < 0 := by
  have h := scaledA_anti ha hb hd (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [scaledA_eq ha hb hd ht,scaledA_eq ha hb hd le_rfl,slopeA_one ha hb hd] at h
  have h1 := log_pos ha
  exact neg_of_mul_neg_right (lt_of_le_of_lt h (mul_neg_of_pos_of_neg
    (scaleA_pos ha hb hd le_rfl) (div_neg_of_neg_of_pos (neg_neg_of_pos (gapA_pos ha hd hb))
      (by positivity)))) (scaleA_pos ha hb hd ht).le

def claim_22 : Prop :=
  ∀ a b d : ℝ, 1 < a → 0 < b → 1 < d → constA a b d ≤ costA a b d ∧
    AntitoneOn (scaledA a b d) (Ici 1) ∧
    ∀ t : ℝ, 1 ≤ t → 0 < scaleA a b d t ∧
      deriv (scaleA a b d) t = log (rateA a b d)*rateA a b d^t ∧
      scaledA a b d t = scaleA a b d t*slopeA a b d t ∧
      deriv (scaledA a b d) t = scaledSlope a b d t ∧ scaledSlope a b d t ≤ 0 ∧
      log (rateA a b d)*(1+(a-1)/(b+1)^t) ≤ log (b+1)*(1-initA d/rateA a b d^t) ∧
      slopeA a b d t < 0

theorem prove_claim_22 : claim_22 := by
  intro a b d ha hb hd
  exact ⟨(constA_lt ha hb hd).le,scaledA_anti ha hb hd,fun t ht =>
    ⟨scaleA_pos ha hb hd ht,(scaleA_deriv ha hb hd t).deriv,scaledA_eq ha hb hd ht,
     (scaledA_deriv ha hb hd t).deriv,scaledSlope_nonpos ha hb hd ht,rateA_comp ha hb hd ht,
     slopeA_neg ha hb hd ht⟩⟩

noncomputable def termA (a b d t : ℝ) := initA d/(rateA a b d)^t

noncomputable def termB (a b d t : ℝ) :=
  ((a+b)/(a*d+b))^t*((a+b)^t/denA a b t)^weightA a d

noncomputable def diffA (a b d t : ℝ) :=
  log (termB a b d t)-log (1-termA a b d t)

noncomputable def linearA (a b d t : ℝ) :=
  t*(constA a b d+log (rateA a b d))-weightA a d*log (denA a b t)-log (scaleA a b d t)

theorem termA_bounds (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    0 < termA a b d t ∧ termA a b d t < 1 := by
  have hr := rateA_gt ha hb hd
  have hi := initA_bounds hd
  have hu := Real.one_le_rpow hr.le (show 0 ≤ t by linarith)
  exact ⟨div_pos hi.1 (one_pos.trans_le hu), (div_lt_one (one_pos.trans_le hu)).mpr
    (hi.2.trans_le hu)⟩

theorem termB_pos (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (t : ℝ) : 0 < termB a b d t := by
  have hn := denA_pos ha hb t
  unfold termB
  positivity

theorem diffA_eq (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (hm : 0 < scaleA a b d t) :
    diffA a b d t = linearA a b d t := by
  have hr := rateA_gt ha hb hd
  have hrp := one_pos.trans hr
  have hn := denA_pos ha hb t
  have hu : 1-termA a b d t = scaleA a b d t/rateA a b d^t := by
    rw [termA,scaleA,sub_div,div_self (by positivity)]
  rw [diffA,linearA,hu,termB,Real.log_mul (by positivity) (by positivity),Real.log_rpow
    (by positivity),Real.log_rpow (by positivity),Real.log_div (by positivity) hn.ne',
    Real.log_div hm.ne' (by positivity),Real.log_rpow (by positivity),Real.log_rpow hrp,constA]
  ring

theorem linearA_deriv (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    HasDerivAt (linearA a b d) (slopeA a b d t) t := by
  have hn := denA_pos ha hb t
  have hm := scaleA_pos ha hb hd ht
  convert (((hasDerivAt_id' t).mul_const (constA a b d+log (rateA a b d))).sub
    (((denA_deriv hb a t).log hn.ne').const_mul (weightA a d))).sub
      ((scaleA_deriv ha hb hd t).log hm.ne') using 1
  · rfl
  rw [slopeA,costA,show rateA a b d^t = scaleA a b d t+initA d by rw [scaleA,sub_add_cancel]]
  field_simp
  ring

theorem diffA_deriv (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    HasDerivAt (diffA a b d) (slopeA a b d t) t := by
  apply (linearA_deriv ha hb hd ht).congr_of_eventuallyEq
  filter_upwards [(scaleA_deriv ha hb hd t).continuousAt.eventually
    (lt_mem_nhds (scaleA_pos ha hb hd ht))] with u hu
  exact diffA_eq ha hb hd hu

theorem diffA_one (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) : diffA a b d 1 = 0 := by
  have h : termB a b d 1 = 1-termA a b d 1 := by
    rw [termB,termA,Real.rpow_one,Real.rpow_one,Real.rpow_one,denA_one,
      div_self (by positivity),Real.one_rpow,mul_one,initA,rateA]
    field_simp
    ring
  rw [diffA,h,sub_self]

theorem diffA_anti (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) :
    StrictAntiOn (diffA a b d) (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun x hx => (diffA_deriv ha hb hd hx).continuousAt.continuousWithinAt
  intro x hx
  have hp : 1 ≤ x := interior_subset hx
  rw [(diffA_deriv ha hb hd hp).deriv]
  exact slopeA_neg ha hb hd hp

theorem termA_eq (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (t : ℝ) :
    termA a b d t = (a*(d-1)/(a+a*(d-1)+b))^t*(d/(d-1))^(t-1) := by
  have hx : 0 < d-1 := by linarith
  have hr := one_pos.trans (rateA_gt ha hb hd)
  have hi := (initA_bounds hd).1
  rw [Real.rpow_sub (by positivity),Real.rpow_one,
    ← mul_div_assoc,← Real.mul_rpow (by positivity) (by positivity),
    show a*(d-1)/(a+a*(d-1)+b)*(d/(d-1)) = (rateA a b d)⁻¹ by
      rw [rateA,inv_div,show a+a*(d-1) = a*d by ring];field_simp,
    Real.inv_rpow hr.le,termA,initA]
  field_simp

def claim_23 : Prop :=
  ∀ a b d : ℝ, 1 < a → 0 < b → 1 < d → diffA a b d 1 = 0 ∧
    deriv (diffA a b d) 1 = -gapA a d b/((a+b)*log a) ∧ deriv (diffA a b d) 1 < 0 ∧
    StrictAntiOn (diffA a b d) (Ici 1) ∧ ∀ t : ℝ, 1 ≤ t →
    deriv (diffA a b d) t = slopeA a b d t ∧ diffA a b d t ≤ 0 ∧
    (diffA a b d t = 0 ↔ t = 1) ∧
    termA a b d t = (a*(d-1)/(a+a*(d-1)+b))^t*(d/(d-1))^(t-1) ∧
    termA a b d t+termB a b d t ≤ 1 ∧ (termA a b d t+termB a b d t = 1 ↔ t = 1)

theorem prove_claim_23 : claim_23 := by
  intro a b d ha hb hd
  have hm := diffA_anti ha hb hd
  have hz := diffA_one ha hb hd
  have h0 := (diffA_deriv ha hb hd (le_refl 1)).deriv
  refine ⟨hz,h0.trans (slopeA_one ha hb hd),h0.symm ▸ slopeA_neg ha hb hd le_rfl,hm,?_⟩
  intro t ht
  have h1 := hm.antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [hz] at h1
  have h2 : diffA a b d t = 0 ↔ t = 1 := by
    rw [← hz]
    exact hm.injOn.eq_iff (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr le_rfl)
  refine ⟨(diffA_deriv ha hb hd ht).deriv,h1,h2,termA_eq ha hb hd t,?_⟩
  have hp := termB_pos ha hb hd t
  have hq := sub_pos.mpr (termA_bounds ha hb hd ht).2
  rw [diffA,sub_nonpos,Real.log_le_log_iff hp hq] at h1
  rw [diffA,sub_eq_zero,Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr hq)] at h2
  exact ⟨by linarith,(show termA a b d t+termB a b d t = 1 ↔
    termB a b d t = 1-termA a b d t by constructor <;> intro <;> linarith).trans h2⟩

def claim_24 : Prop :=
  ∀ (V : Type) (S : Finset V) (x y w : V → ℝ),
    (∀ i ∈ S, 0 ≤ x i) → (∀ i ∈ S, 0 ≤ y i) → (∀ i ∈ S, 0 ≤ w i) →
    (∑ i ∈ S, w i) = 1 →
    (∏ i ∈ S, (x i)^(w i))+(∏ i ∈ S, (y i)^(w i)) ≤ ∏ i ∈ S, (x i+y i)^(w i)

theorem prove_claim_24 : claim_24 := by
  intro V S x y w hx hy hw hw1
  by_cases hp : ∀ i ∈ S, 0 < x i+y i
  · have pos : 0 < ∏ i ∈ S, (x i+y i)^(w i) :=
      Finset.prod_pos fun i hi => Real.rpow_pos_of_pos (hp i hi) _
    rw [← div_le_one pos,add_div,← prod_div_distrib,← prod_div_distrib]
    have hm (f : V → ℝ) (h : ∀ i ∈ S, 0 ≤ f i) :
        (∏ i ∈ S, (f i)^(w i)/(x i+y i)^(w i)) ≤ ∑ i ∈ S, w i*(f i/(x i+y i)) := by
      refine le_trans ?_ (Real.geom_mean_le_arith_mean_weighted S w (fun i => f i/(x i+y i)) hw hw1
        (fun i hi => div_nonneg (h i hi) (hp i hi).le))
      exact le_of_eq (prod_congr rfl (fun i hi => (Real.div_rpow (h i hi) (hp i hi).le _).symm))
    apply (add_le_add (hm _ hx) (hm _ hy)).trans
    rw [← sum_add_distrib]
    apply le_of_eq
    refine Eq.trans ?_ hw1
    apply sum_congr rfl
    intro i hi
    rw [← mul_add,← add_div,div_self (hp i hi).ne',mul_one]
  push Not at hp
  obtain ⟨i,hi,hn⟩ := hp
  have hx0 := hx i hi
  have hy0 := hy i hi
  by_cases hw0 : w i = 0
  · have hh : ∀ j ∈ S, w j = 0 ∨ 0 < w j :=
      fun j hj => (hw j hj).eq_or_lt.imp_left Eq.symm
    have hm : (∑ j ∈ S.filter (fun j => 0 < w j), w j) = 1 := by
      rw [← hw1]
      exact sum_subset (filter_subset _ _) (fun j hj h =>
        (hh j hj).resolve_right (fun h' => h (mem_filter.mpr ⟨hj,h'⟩)))
    have hS : (S.filter (fun j => 0 < w j)).card < S.card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset (filter_subset _ _)).mpr
        ⟨i,hi,fun h => (mem_filter.mp h).2.ne hw0.symm⟩)
    have hp' (f : V → ℝ) :
        (∏ j ∈ S.filter (fun j => 0 < w j), f j^w j) = ∏ j ∈ S, f j^w j :=
      prod_subset (filter_subset _ _) (fun j hj h => by
        rw [(hh j hj).resolve_right (fun h' => h (mem_filter.mpr ⟨hj,h'⟩)), Real.rpow_zero])
    rw [← hp' x,← hp' y,← hp' (fun j => x j+y j)]
    exact prove_claim_24 V _ x y w (fun j hj => hx j (mem_filter.mp hj).1)
      (fun j hj => hy j (mem_filter.mp hj).1) (fun j hj => hw j (mem_filter.mp hj).1) hm
  rw [prod_eq_zero hi (by rw [show x i = 0 by linarith,Real.zero_rpow hw0]),
    prod_eq_zero hi (by rw [show y i = 0 by linarith,Real.zero_rpow hw0]),add_zero]
  exact Finset.prod_nonneg fun j hj => Real.rpow_nonneg (add_nonneg (hx j hj) (hy j hj)) _
termination_by V S x y w _ _ _ _ => S.card

theorem holderPair {r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r+s = 1) :
    a^r*x^s+b^r*y^s ≤ (a+b)^r*(x+y)^s := by
  have h := prove_claim_24 Bool {true,false} (fun i => if i then a else x)
    (fun i => if i then b else y) (fun i => if i then r else s)
    (by rintro (_|_) _ <;> simp [ha,hx]) (by rintro (_|_) _ <;> simp [hb,hy])
    (by rintro (_|_) _ <;> simp [hr,hs]) (by simp [he])
  simpa using h

theorem holderPair_eq (ha : 1 < a) (hb : 0 < b) (ht : 0 < t) (ht' : t < 1) :
    a^t+b < (a+b)^t*(1+b)^(1-t) := by
  have h := (softL_strict hb).2 (Set.mem_univ (log a)) (Set.mem_univ 0) (log_pos ha).ne'
    ht (sub_pos.mpr ht') (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,softL,exp_log (by positivity : 0 < a),exp_zero] at h
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity),
    Real.log_rpow (by positivity),Real.rpow_def_of_pos (by positivity),mul_comm (log a)]
  exact h

def claim_25 : Prop :=
  ∀ a b t : ℝ, 0 < a → 0 < b → 0 ≤ t → t ≤ 1 →
    a^t+b ≤ (a+b)^t*(1+b)^(1-t) ∧
    (1 < a → (a^t+b = (a+b)^t*(1+b)^(1-t) ↔ t = 0 ∨ t = 1))

theorem prove_claim_25 : claim_25 := by
  intro a b t ha hb ht ht'
  have h := holderPair ha.le hb.le (zero_le_one : (0:ℝ) ≤ 1) hb.le ht
    (sub_nonneg.mpr ht') (by ring)
  rw [Real.one_rpow,mul_one,← Real.rpow_add hb,show t+(1-t)=1 by ring,Real.rpow_one] at h
  refine ⟨h,fun ha' => ⟨fun he => ?_,?_⟩⟩
  · by_contra! hn
    exact (holderPair_eq ha' hb (lt_of_le_of_ne ht hn.1.symm) (lt_of_le_of_ne ht' hn.2)).ne he
  rintro (rfl|rfl) <;> simp

variable {u v w : ℝ}

theorem denA_pow (hd : 1 < d) (hv : 1 < v) : 1 < d^(v-1) :=
  Real.one_lt_rpow hd (sub_pos.mpr hv)

theorem kA_pow (hd : 1 < d) (hv : 1 < v) :
    weightA (d^(v-1)) d = 1/(v-1) := by
  rw [weightA,Real.log_rpow (by positivity)]
  have hp := log_pos hd
  field_simp

theorem powA_eq (hd : 0 < d) (v : ℝ) : d^(v-1)*d = d^v := by
  rw [Real.rpow_sub hd,Real.rpow_one,div_mul_cancel₀ _ hd.ne']

noncomputable def pairX (d v t : ℝ) := (d-1)*d^(v*t-1)
noncomputable def pairY (a b v t : ℝ) := ((a+b)^(v*t)/denA a b t)^(1/(v-1))

theorem termA_pair (hd : 1 < d) (hb : 0 < b) (v t : ℝ) :
    (d^v+b)^t*termA (d^(v-1)) b d t = pairX d v t := by
  have hd' : 0 < d := by linarith
  rw [termA,rateA,powA_eq hd',Real.div_rpow (by positivity) (by positivity),initA,pairX,
    Real.rpow_sub hd',Real.rpow_one,Real.rpow_mul hd'.le]
  field_simp

theorem termB_pair (hd : 1 < d) (hb : 0 < b) (hv : 1 < v) (t : ℝ) :
    (d^v+b)^t*termB (d^(v-1)) b d t = pairY (d^(v-1)) b v t := by
  have hd' : 0 < d := by linarith
  have hn := denA_pos (denA_pow hd hv) hb t
  rw [termB,powA_eq hd',kA_pow hd hv,Real.div_rpow (by positivity) (by positivity),pairY,
    ← mul_assoc,mul_div_cancel₀ _ (by positivity),Real.div_rpow (by positivity) hn.le,
    Real.div_rpow (by positivity) hn.le,← mul_div_assoc,
    ← Real.rpow_mul (by positivity),← Real.rpow_add (by positivity),
    ← Real.rpow_mul (by positivity)]
  congr 2
  field_simp
  ring

theorem pairX_eq (hd : 1 < d) (hv : 1 < v) (t : ℝ) :
    ((d-1)*d^(v-1))^(1/v)*(pairX d v t)^((v-1)/v) = d^((v-1)*t)*(d-1) := by
  have hp : 0 < d-1 := by linarith
  rw [pairX,Real.mul_rpow hp.le (by positivity),Real.mul_rpow hp.le (by positivity),mul_mul_mul_comm,
    ← Real.rpow_add hp,show 1/v+(v-1)/v = 1 by field_simp;ring,Real.rpow_one,
    ← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by positivity),mul_comm (d-1)]
  congr 2
  field_simp
  ring

theorem pairY_eq (ha : 1 < a) (hb : 0 < b) (hv : 1 < v) (t : ℝ) :
    denA a b t^(1/v)*(pairY a b v t)^((v-1)/v) = (a+b)^t := by
  have hn := denA_pos ha hb t
  rw [pairY,← Real.rpow_mul (by positivity),show 1/(v-1)*((v-1)/v) = 1/v by field_simp,
    Real.div_rpow (by positivity) hn.le,mul_div_cancel₀ _ (by positivity),
    ← Real.rpow_mul (by positivity),show v*t*(1/v) = t by field_simp]

def claim_26 : Prop :=
  ∀ d b v t : ℝ, 1 < d → 0 < b → 1 < v → 1 ≤ t →
    let a := d^(v-1)
    let X := pairX d v t
    let Y := pairY a b v t
    d^((v-1)*t)*(d-1)+(a+b)^t =
      ((d-1)*a)^(1/v)*X^((v-1)/v)+denA a b t^(1/v)*Y^((v-1)/v) ∧
    d^((v-1)*t)*(d-1)+(a+b)^t ≤
      (d^v+(b+1)^t-1)^(1/v)*(X+Y)^((v-1)/v) ∧
    X+Y ≤ (d^v+b)^t ∧ (X+Y = (d^v+b)^t ↔ t = 1)

theorem prove_claim_26 : claim_26 := by
  intro d b v t hd hb hv ht
  dsimp only
  have ha := denA_pow hd hv
  have hn := denA_pos ha hb t
  have hp : 0 < pairX d v t := by unfold pairX;positivity
  have hq : 0 < pairY (d^(v-1)) b v t := by unfold pairY;positivity
  have h := holderPair (show 0 ≤ (d-1)*d^(v-1) by positivity) hn.le hp.le hq.le
    (show 0 ≤ 1/v by positivity) (show 0 ≤ (v-1)/v by positivity) (by field_simp;ring)
  rw [pairX_eq hd hv,pairY_eq ha hb hv,
    show (d-1)*d^(v-1)+denA (d^(v-1)) b t = d^v+(b+1)^t-1 by
      rw [denA,← powA_eq (by positivity : 0 < d) v];ring] at h
  have hh := (prove_claim_23 _ _ _ ha hb hd).2.2.2.2 t ht
  have hh' := hh.2.2.2.2
  refine ⟨by rw [pairX_eq hd hv,pairY_eq ha hb hv],h,?_⟩
  rw [← termA_pair hd hb,← termB_pair hd hb hv,← mul_add]
  have ht0 : 0 < (d^v+b)^t := by positivity
  exact ⟨mul_le_of_le_one_right ht0.le hh'.1,
    (mul_right_eq_self₀.trans (or_iff_left ht0.ne')).trans hh'.2⟩

theorem tPower_eq (hq : 0 ≤ q) (hu : 1 ≤ u) (w : ℝ) :
    ((1+q)^u-1+1)^(w/u) = (1+q)^w := by
  rw [sub_add_cancel,← Real.rpow_mul (by positivity),mul_div_cancel₀ _ (by positivity : u ≠ 0)]

noncomputable def mainLeft (p q u v w : ℝ) :=
  (1+p)^((v-1)*(w/u))*p+(mix p q (v-1) u)^(w/u)

noncomputable def mainRight (p q u v w : ℝ) :=
  (mix p q v u)^(w*(v-1)/(u*v))*(mix p q v w)^(1/v)

theorem main_strict (hp : 0 < p) (hq : 0 < q) (hu : 1 ≤ u) (hv : 1 < v) (hw : u < w) :
    mainLeft p q u v w < mainRight p q u v w := by
  have hd : 1 < 1+p := by linarith
  have hb := sub_pos.mpr (Real.one_lt_rpow (by linarith : 1 < 1+q) (by positivity : 0 < u))
  have ht : 1 < w/u := (one_lt_div (by positivity)).mpr hw
  have hh := (prove_claim_26 _ _ _ _ hd hb hv ht.le).2
  have hk := lt_of_le_of_ne hh.2.1 (mt hh.2.2.mp ht.ne')
  have hy := denA_pos (denA_pow hd hv) hb (w/u)
  have hu0 := mix_pos hp.le hq.le (by positivity : 0 ≤ v) (by linarith : 0 ≤ w)
  have hv0 := mix_pos hp.le hq.le (by positivity : 0 ≤ v) (by positivity : 0 ≤ u)
  have ha : ∀ r : ℝ, (1+p)^r+((1+q)^u-1) = mix p q r u := by intro r;unfold mix;ring
  have h := hh.1.trans_lt (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (by unfold pairX pairY;positivity) hk (by positivity : 0 < (v-1)/v))
    (by rw [tPower_eq hq.le hu,add_comm];exact Real.rpow_pos_of_pos hu0 _))
  rw [add_sub_cancel_left,ha,ha,tPower_eq hq.le hu,add_comm ((1+p)^v),
    ← Real.rpow_mul hv0.le,show w/u*((v-1)/v) = w*(v-1)/(u*v) by ring] at h
  rw [mainRight,mul_comm (mix p q v u ^ _)]
  exact h

theorem main_eq_w (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    mainLeft p q u v u = mainRight p q u v u := by
  have h := mix_pos hp hq (by positivity : 0 ≤ v) (by positivity : 0 ≤ u)
  rw [mainLeft,mainRight,div_self (by positivity),mul_one,Real.rpow_one,← Real.rpow_add h,
    show u*(v-1)/(u*v)+1/v = 1 by field_simp;ring,Real.rpow_one,mix,mix,
    ← powA_eq (by positivity : 0 < 1+p) v]
  ring

theorem main_eq_v (_hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 1 ≤ u) (w : ℝ) :
    mainLeft p q u 1 w = mainRight p q u 1 w := by
  simp only [mainLeft, mainRight, mix, sub_self,zero_mul,mul_zero,Real.rpow_zero,one_mul,
    add_sub_cancel_right,zero_div,Real.rpow_one,div_one,
    ← Real.rpow_mul (by positivity : 0 ≤ 1+q),mul_div_cancel₀ _ (by positivity : u ≠ 0)]
  ring

theorem main_eq_p (hq : 0 ≤ q) (hu : 1 ≤ u) (hv : 1 ≤ v) (w : ℝ) :
    mainLeft 0 q u v w = mainRight 0 q u v w := by
  have h : 0 < 1+q := by positivity
  simp only [mainLeft,mainRight,mix,mul_zero,zero_add,add_zero,Real.one_rpow,add_sub_cancel_right,
    ← Real.rpow_mul h.le,← Real.rpow_add h]
  congr 1
  field_simp
  ring

theorem main_eq_q (hp : 0 ≤ p) (hu : 1 ≤ u) (hv : 1 ≤ v) (w : ℝ) :
    mainLeft p 0 u v w = mainRight p 0 u v w := by
  have h : 0 < 1+p := by positivity
  simp only [mainLeft,mainRight,mix,add_zero,Real.one_rpow,add_sub_cancel_left,
    ← Real.rpow_mul h.le,← Real.rpow_add h]
  rw [show v*(w*(v-1)/(u*v))+v*(1/v) = (v-1)*(w/u)+1 by field_simp,
    Real.rpow_add h,Real.rpow_one]
  ring

def claim_27 : Prop :=
  ∀ p q u v w : ℝ, 0 ≤ p → 0 ≤ q → 1 ≤ u → u ≤ w → 1 ≤ v → v ≤ w →
    mainLeft p q u v w ≤ mainRight p q u v w ∧
    (mainLeft p q u v w = mainRight p q u v w ↔ v = 1 ∨ w = u ∨ p*q = 0)

theorem prove_claim_27 : claim_27 := by
  intro p q u v w hp hq hu hw hv _
  by_cases h : v = 1 ∨ w = u ∨ p*q = 0
  · have hh : mainLeft p q u v w = mainRight p q u v w := by
      rcases h with h|h|h
      · rw [h];exact main_eq_v hp hq hu w
      · rw [h];exact main_eq_w hp hq hu hv
      rcases mul_eq_zero.mp h with h|h
      · rw [h];exact main_eq_p hq hu hv w
      · rw [h];exact main_eq_q hp hu hv w
    exact ⟨hh.le,iff_of_true hh h⟩
  have h' := h
  push Not at h'
  have hs := main_strict (lt_of_le_of_ne hp (left_ne_zero_of_mul h'.2.2).symm)
    (lt_of_le_of_ne hq (right_ne_zero_of_mul h'.2.2).symm)
    hu (lt_of_le_of_ne hv h'.1.symm) (lt_of_le_of_ne hw h'.2.1.symm)
  exact ⟨hs.le,iff_of_false hs.ne h⟩

variable {f : ℝ}

noncomputable def capCut (p q D u f : ℝ) :=
  mix p q D f^(1/D) / mix p q D u^(f/(u*D))

def claim_28 : Prop :=
  ∀ p q D u f : ℝ, 0 < p → 0 < q → 0 < D → 0 < u → 0 ≤ f → f ≤ u →
    mix p q D f ≤ mix p q D u^(f/u)*(1+p)^(D*(1-f/u)) ∧
    (mix p q D f = mix p q D u^(f/u)*(1+p)^(D*(1-f/u)) ↔ f = 0 ∨ f = u) ∧
    capCut p q D u f ≤ (1+p)^(1-f/u) ∧
    (capCut p q D u f = (1+p)^(1-f/u) ↔ f = 0 ∨ f = u)

theorem prove_claim_28 : claim_28 := by
  intro p q D u f hp hq hD hu hf hfu
  have h1 := Real.one_lt_rpow (by linarith : 1 < 1+q) hu
  have h2 := Real.one_lt_rpow (by linarith : 1 < 1+p) hD
  obtain ⟨h,h'⟩ := prove_claim_25 _ _ (f/u) (one_pos.trans h1) (sub_pos.mpr h2)
    (div_nonneg hf hu.le) ((div_le_one hu).mpr hfu)
  specialize h' h1
  rw [div_eq_zero_iff,or_iff_left hu.ne',(div_eq_one_iff_eq hu.ne')] at h'
  rw [← Real.rpow_mul (by positivity),mul_div_cancel₀ _ hu.ne',
    show 1+((1+p)^D-1) = (1+p)^D by ring,
    ← Real.rpow_mul (by positivity),← add_sub_assoc,← add_sub_assoc] at h h'
  change mix p q D f ≤ mix p q D u^(f/u)*(1+p)^(D*(1-f/u)) at h
  refine ⟨h,h',?_⟩
  have hm := mix_pos hp.le hq.le hD.le hf
  have hn := mix_pos hp.le hq.le hD.le hu.le
  have ht : 0 < 1/D := by positivity
  have hs : (mix p q D u^(f/u)*(1+p)^(D*(1-f/u)))^(1/D) =
      (1+p)^(1-f/u)*mix p q D u^(f/(u*D)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hn.le,
      ← Real.rpow_mul (by positivity),show D*(1-f/u)*(1/D) = 1-f/u by field_simp,
      show f/u*(1/D) = f/(u*D) by ring,mul_comm]
  rw [capCut,div_le_iff₀ (by positivity),div_eq_iff (by positivity),← hs]
  refine ⟨Real.rpow_le_rpow hm.le h ht.le,?_⟩
  refine Iff.trans ?_ h'
  constructor
  · exact fun he => h.eq_or_lt.resolve_right fun hs => (Real.rpow_lt_rpow hm.le hs ht).ne he
  intro he
  exact congrArg (fun x : ℝ => x^(1/D)) he

theorem finite_prod_rpow (S : Finset V) (z : V → ℝ)
    (hz : ∀ i ∈ S, 0 ≤ z i) (r : ℝ) :
    (∏ i ∈ S, z i)^r = ∏ i ∈ S, z i^r := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hS : ∀ j ∈ S, 0 ≤ z j := fun j hj => hz _ (mem_insert_of_mem hj)
    rw [prod_insert hi,prod_insert hi,Real.mul_rpow (hz i (mem_insert_self _ _)) (prod_nonneg hS),ih hS]

omit [DecidableEq V] in
theorem prod_sharp {S : Finset V} {r z : V → ℝ} (hr : ∀ i ∈ S, 0 < r i)
    (hz : ∀ i ∈ S, r i ≤ z i) (he : (∏ i ∈ S, r i) = ∏ i ∈ S, z i) :
    ∀ i ∈ S, r i = z i := by
  intro i hi
  exact (hz i hi).eq_or_lt.resolve_right fun h =>
    (Finset.prod_lt_prod₀ hr hz ⟨i,hi,h⟩).ne he

omit [DecidableEq V] in
theorem root_prod_const (S : Finset V) (hs : S.Nonempty) (hx : 0 < x) :
    (∏ _i ∈ S, x^(1/(S.card:ℝ))) = x := by
  have hc := Finset.card_pos.mpr hs
  rw [Finset.prod_const,← Real.rpow_natCast,one_div,Real.rpow_inv_rpow hx.le (by positivity)]

omit [DecidableEq V] in
theorem simplex_holder (S : Finset V) (hs : S.Nonempty) (z r : V → ℝ)
    (hz : ∀ i ∈ S, 0 ≤ z i) (hr : ∀ i ∈ S, 0 ≤ r i) :
    (∏ i ∈ S, z i)+(∏ i ∈ S, r i) ≤
      ∏ i ∈ S, (z i^(S.card:ℝ)+r i^(S.card:ℝ))^(1/(S.card:ℝ)) := by
  have hc := Finset.card_pos.mpr hs
  have h := prove_claim_24 V S (fun i => z i^(S.card:ℝ)) (fun i => r i^(S.card:ℝ))
    (fun _ => 1/(S.card:ℝ)) (fun i hi => Real.rpow_nonneg (hz i hi) _)
    (fun i hi => Real.rpow_nonneg (hr i hi) _) (fun _ _ => by positivity)
    (by rw [sum_const,nsmul_eq_mul,mul_one_div_cancel (by positivity)])
  apply le_trans (le_of_eq ?_) h
  congr 1
  · exact prod_congr rfl fun i hi => by rw [one_div,Real.rpow_rpow_inv (hz i hi) (by positivity)]
  exact prod_congr rfl fun i hi => by rw [one_div,Real.rpow_rpow_inv (hr i hi) (by positivity)]

noncomputable def bonus (p : ℝ) (s : ℕ) := if s = 0 then 1+p else 1

theorem bonus_pos (hp : 0 ≤ p) (s : ℕ) : 0 < bonus p s := by unfold bonus;split <;> positivity

noncomputable def preRow (p q D : ℝ) (S : Finset V) (k : V → ℝ) :=
  edgeVal p q ((S.card:ℝ)+1) D * ∏ i ∈ S, edgeVal p q ((S.card:ℝ)+1) (k i)

noncomputable def postRow (p q : ℝ) (S : Finset V) (k : V → ℝ) :=
  bonus q S.card * ∏ i ∈ S, edgeVal p q S.card (k i)

noncomputable def payRow (p D : ℝ) (S : Finset V) (k : V → ℝ) :=
  p^(1/D) * ∏ i ∈ S, (1+p)^(1/k i)

noncomputable def midRow (p q D : ℝ) (S : Finset V) (k : V → ℝ) :=
  (postRow p q S k^D+payRow p D S k^D)^(1/D)

noncomputable def holdRow (p q D : ℝ) (S : Finset V) (k : V → ℝ) :=
  ((∏ i ∈ S, (mainLeft p q (k i) ((S.card:ℝ)+1) D)^(1/(S.card:ℝ))))^(1/D)

omit [DecidableEq V] in
theorem rows_pos (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    {S : Finset V} {k : V → ℝ} (hk : ∀ i ∈ S, 0 < k i) :
    0 < preRow p q D S k ∧ 0 < postRow p q S k ∧ 0 < payRow p D S k ∧
    0 < midRow p q D S k := by
  have h1 : 0 < preRow p q D S k := mul_pos
    (edgeVal_pos hp.le hq.le (by positivity) hD.le)
    (prod_pos fun i hi => edgeVal_pos hp.le hq.le (by positivity) (hk i hi).le)
  have h2 : 0 < postRow p q S k := mul_pos (bonus_pos hq.le _)
    (prod_pos fun i hi => edgeVal_pos hp.le hq.le (by positivity) (hk i hi).le)
  have h3 : 0 < payRow p D S k :=
    mul_pos (by positivity) (prod_pos fun _ _ => by positivity)
  exact ⟨h1,h2,h3,by unfold midRow;positivity⟩

theorem mainLeft_pos (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 1 ≤ v) (w : ℝ) :
    0 < mainLeft p q u v w := by
  have h := mix_pos hp.le hq.le (sub_nonneg.mpr hv) hu.le
  unfold mainLeft;positivity

theorem mainRight_pos (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 1 ≤ v) (hw : 0 < w) :
    0 < mainRight p q u v w := by
  have hu' := mix_pos hp.le hq.le (by positivity : 0 ≤ v) hu.le
  have hw' := mix_pos hp.le hq.le (by positivity : 0 ≤ v) hw.le
  unfold mainRight;positivity

theorem mainLeft_parts (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hu : 0 < u) (D : ℝ) :
    (edgeVal p q x u^D)^x + ((p^(1/x))*((1+p)^(1/u))^D)^x =
      mainLeft p q u (x+1) D := by
  have hx' := mix_pos hp.le hq.le hx.le hu.le
  rw [mainLeft,add_sub_cancel_right,edgeVal,
    ← Real.rpow_mul hx'.le,← Real.rpow_mul hx'.le,
    Real.mul_rpow (by positivity) (by positivity),one_div x,Real.rpow_inv_rpow hp.le hx.ne',
    ← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),
    show 1/(u*x)*D*x = D/u by field_simp,show 1/u*(D*x) = x*(D/u) by ring,mul_comm p,add_comm]

theorem mainRight_parts (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) (hu : 0 < u) (hD : 0 < D) :
    mainRight p q u (x+1) D ^ (1/x) =
      (edgeVal p q (x+1) D ^ D)^(1/x)*edgeVal p q (x+1) u ^ D := by
  have hu' := mix_pos hp.le hq.le (by positivity : 0 ≤ x+1) hu.le
  have hw' := mix_pos hp.le hq.le (by positivity : 0 ≤ x+1) hD.le
  rw [mainRight,add_sub_cancel_right,Real.mul_rpow (by positivity) (by positivity),
    edgeVal,edgeVal,← Real.rpow_mul hu'.le,← Real.rpow_mul hu'.le,← Real.rpow_mul hw'.le,
    ← Real.rpow_mul hw'.le,← Real.rpow_mul hw'.le,
    show D*x/(u*(x+1))*(1/x) = 1/(u*(x+1))*D by field_simp,
    show 1/(D*(x+1))*D = 1/(x+1) by field_simp,mul_comm]

omit [DecidableEq V] in
theorem row_holder (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    {S : Finset V} (hs : S.Nonempty) {k : V → ℝ} (hk : ∀ i ∈ S, 0 < k i) :
    midRow p q D S k ≤ holdRow p q D S k := by
  have hc := Finset.card_pos.mpr hs
  have hc' : 0 < (S.card:ℝ) := by positivity
  have he (i) (hi : i ∈ S) := edgeVal_pos hp.le hq.le hc'.le (hk i hi).le
  have h := simplex_holder S hs (fun i => edgeVal p q S.card (k i)^D)
    (fun i => p^(1/(S.card:ℝ))*((1+p)^(1/k i))^D)
    (fun i hi => Real.rpow_nonneg (he i hi).le _) (fun i _ => by positivity)
  have hs' := rows_pos hp hq hD hk
  unfold midRow holdRow
  apply Real.rpow_le_rpow (by have h1 := hs'.2.1;have h2 := hs'.2.2.1; positivity) _ (by positivity)
  apply le_trans _ (h.trans (le_of_eq (prod_congr rfl fun i hi => by
    rw [mainLeft_parts hp hq hc' (hk i hi)])))
  rw [postRow,payRow,bonus,ite_eq_right hc.ne',one_mul,
    finite_prod_rpow _ _ (fun i hi => (he i hi).le),
    Real.mul_rpow (by positivity) (prod_nonneg (fun _ _ => by positivity)),
    finite_prod_rpow _ _ (fun _ _ => by positivity),
    prod_mul_distrib,root_prod_const S hs hp,one_div D,Real.rpow_inv_rpow hp.le hD.ne']

omit [DecidableEq V] in
theorem row_distribute (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    {S : Finset V} (hs : S.Nonempty) {k : V → ℝ} (hk : ∀ i ∈ S, 0 < k i) :
    (∏ i ∈ S, (mainRight p q (k i) ((S.card:ℝ)+1) D)^(1/(S.card:ℝ))) = preRow p q D S k^D := by
  have hc := Finset.card_pos.mpr hs
  have hc' : 0 < (S.card:ℝ) := by positivity
  have he := edgeVal_pos hp.le hq.le (by positivity : 0 ≤ (S.card:ℝ)+1) hD.le
  have hp' (i) (hi : i ∈ S) := edgeVal_pos hp.le hq.le (by positivity : 0 ≤ (S.card:ℝ)+1) (hk i hi).le
  apply Eq.trans (prod_congr rfl fun i hi => mainRight_parts hp hq hc' (hk i hi) hD)
  rw [prod_mul_distrib,root_prod_const S hs (Real.rpow_pos_of_pos he D),preRow,
    Real.mul_rpow he.le (prod_nonneg fun i hi => (hp' i hi).le),
    finite_prod_rpow _ _ (fun i hi => (hp' i hi).le)]

def claim_29 : Prop :=
  ∀ (V : Type) (S : Finset V) (k : V → ℝ) (p q D : ℝ),
    S.Nonempty → 0 < p → 0 < q → (S.card:ℝ)+1 ≤ D →
    (∀ i ∈ S, 1 ≤ k i ∧ k i ≤ D) →
    midRow p q D S k ≤ holdRow p q D S k ∧ holdRow p q D S k ≤ preRow p q D S k ∧
    (∏ i ∈ S, (mainRight p q (k i) ((S.card:ℝ)+1) D)^(1/(S.card:ℝ))) = preRow p q D S k^D ∧
    (holdRow p q D S k = preRow p q D S k → ∀ i ∈ S, k i = D)

theorem prove_claim_29 : claim_29 := by
  intro V S k p q D hs hp hq hd hk
  have hc := Finset.card_pos.mpr hs
  have hc' : 0 < (S.card:ℝ) := by positivity
  have h1 : 1 ≤ (S.card:ℝ)+1 := by linarith
  have hD : 0 < D := by linarith
  have hk' (i) (hi : i ∈ S) := one_pos.trans_le (hk i hi).1
  have ht := row_distribute hp hq hD hs hk'
  have hpre := (rows_pos hp hq hD hk').1
  let r := fun i => (mainLeft p q (k i) ((S.card:ℝ)+1) D)^(1/(S.card:ℝ))
  let z := fun i => (mainRight p q (k i) ((S.card:ℝ)+1) D)^(1/(S.card:ℝ))
  have hm (i) (hi : i ∈ S) := prove_claim_27 p q (k i) _ D hp.le hq.le
    (hk i hi).1 (hk i hi).2 h1 hd
  have hr0 (i) (hi : i ∈ S) := mainLeft_pos hp hq (hk' i hi) h1 D
  have hr (i) (hi : i ∈ S) : 0 < r i := Real.rpow_pos_of_pos (hr0 i hi) _
  have hz (i) (hi : i ∈ S) : r i ≤ z i :=
    Real.rpow_le_rpow (hr0 i hi).le (hm i hi).1 (by positivity)
  have hpz := Finset.prod_pos hr
  refine ⟨row_holder hp hq hD hs hk',?_,ht,?_⟩
  · rw [holdRow]
    have hh := Real.rpow_le_rpow hpz.le
      (Finset.prod_le_prod₀ (fun i hi => (hr i hi).le) hz) (by positivity : 0 ≤ 1/D)
    change (∏ i ∈ S, r i)^(1/D) ≤ _
    have ht' : (∏ i ∈ S, z i) = preRow p q D S k^D := ht
    rw [one_div D]
    rwa [ht',one_div D,Real.rpow_rpow_inv hpre.le hD.ne'] at hh
  intro he i hi
  have hh := congrArg (fun x : ℝ => x^D) he
  change ((∏ i ∈ S, r i)^(1/D))^D = _ at hh
  rw [one_div,Real.rpow_inv_rpow hpz.le hD.ne'] at hh
  have heq := prod_sharp hr hz (hh.trans ht.symm) i hi
  have he' := (hm i hi).1.eq_or_lt.resolve_right fun h =>
    (Real.rpow_lt_rpow (hr0 i hi).le h (by positivity : 0 < 1/(S.card:ℝ))).ne heq
  rcases (hm i hi).2.mp he' with h|h|h
  · linarith
  · exact h.symm
  exact absurd h (mul_pos hp hq).ne'

theorem rpow_prod_count {n : ℕ} (hx : 0 < x) (r : ℝ) :
    (x^r)^n = x^(r*(n:ℝ)) := by rw [Real.rpow_mul_natCast hx.le]

omit [DecidableEq V] in
theorem row_flat (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    {S : Finset V} {k : V → ℝ} (hk : ∀ i ∈ S, k i = D) :
    preRow p q D S k = mix p q ((S.card:ℝ)+1) D^(1/D) ∧
    postRow p q S k = mix p q S.card D^(1/D) ∧
    payRow p D S k = (p*(1+p)^(S.card:ℝ))^(1/D) := by
  have sub (g : ℝ → ℝ) : (∏ i ∈ S, g (k i)) = (g D)^S.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => congrArg g (hk i hi)
  have h1 := mix_pos hp.le hq.le (by positivity : 0 ≤ (S.card:ℝ)+1) hD.le
  have h2 := mix_pos hp.le hq.le (by positivity : 0 ≤ (S.card:ℝ)) hD.le
  refine ⟨?_,?_,?_⟩
  · rw [preRow,sub (edgeVal p q ((S.card:ℝ)+1)),edgeVal,rpow_prod_count h1,← Real.rpow_add h1]
    congr 1
    field_simp
    ring
  · rw [postRow,sub (edgeVal p q (S.card:ℝ)),bonus]
    by_cases h : S.card = 0
    · simp only [h,ite_true,pow_zero,mul_one,Nat.cast_zero,mix,Real.rpow_zero,
        add_sub_cancel_right,one_div,Real.rpow_rpow_inv (by positivity : 0 ≤ 1+q) hD.ne']
    rw [ite_eq_right h,one_mul,edgeVal,rpow_prod_count h2]
    congr 1
    field_simp
  rw [payRow,sub (fun x => (1+p)^(1/x)),Real.mul_rpow hp.le (by positivity),
    rpow_prod_count (by positivity : 0 < 1+p),← Real.rpow_mul (by positivity),mul_comm (1/D)]

omit [DecidableEq V] in
theorem row_flat_eq (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    {S : Finset V} {k : V → ℝ} (hk : ∀ i ∈ S, k i = D) :
    midRow p q D S k = preRow p q D S k := by
  obtain ⟨h1,h2,h3⟩ := row_flat hp hq hD hk
  have hm := mix_pos hp.le hq.le (Nat.cast_nonneg S.card) hD.le
  rw [midRow,h1,h2,h3,one_div,Real.rpow_inv_rpow hm.le hD.ne',
    Real.rpow_inv_rpow (by positivity) hD.ne']
  congr 1
  rw [mix,mix,Real.rpow_add (by positivity),Real.rpow_one]
  ring

omit [DecidableEq V] in
theorem row_step (hp : 0 < p) (hq : 0 < q) {S : Finset V} {k : V → ℝ}
    (hd : (S.card:ℝ)+1 ≤ D) (hk : ∀ i ∈ S, 1 ≤ k i ∧ k i ≤ D) :
    midRow p q D S k ≤ preRow p q D S k ∧
    (midRow p q D S k = preRow p q D S k ↔ ∀ i ∈ S, k i = D) := by
  have he := row_flat_eq hp hq (show 0 < D by linarith [Nat.cast_nonneg (α := ℝ) S.card])
    (S := S) (k := k)
  rcases S.eq_empty_or_nonempty with h|h
  · subst S;have ht : ∀ i ∈ (∅ : Finset V), k i = D := by simp
    exact ⟨(he ht).le,fun _ => ht,he⟩
  obtain ⟨h1,h2,_,h3⟩ := prove_claim_29 V S k p q D h hp hq hd hk
  exact ⟨h1.trans h2,fun eq => h3 (le_antisymm h2 (eq.symm.trans_le h1)),he⟩

omit [DecidableEq V] in
theorem grid_holder {T : Finset V} (ht : T.Nonempty) (S : V → Finset V) (k : V → ℝ)
    (hp : 0 < p) (hq : 0 < q) (hd : ∀ j ∈ T, ((S j).card:ℝ)+1 ≤ T.card)
    (hk : ∀ j ∈ T, ∀ i ∈ S j, 1 ≤ k i ∧ k i ≤ T.card) :
    (∏ j ∈ T, postRow p q (S j) k)+p*(∏ j ∈ T, ∏ i ∈ S j, (1+p)^(1/k i)) ≤
      ∏ j ∈ T, midRow p q T.card (S j) k ∧
    (∏ j ∈ T, midRow p q T.card (S j) k) ≤ ∏ j ∈ T, preRow p q T.card (S j) k ∧
    ((∏ j ∈ T, midRow p q T.card (S j) k) = (∏ j ∈ T, preRow p q T.card (S j) k) →
      ∀ j ∈ T, ∀ i ∈ S j, k i = T.card) := by
  have hD : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
  have hpos (j) (hj : j ∈ T) := rows_pos hp hq hD
    (S := S j) (k := k) (fun i hi => one_pos.trans_le (hk j hj i hi).1)
  have hstep (j) (hj : j ∈ T) := row_step (k := k) hp hq (hd j hj) (hk j hj)
  refine ⟨?_,Finset.prod_le_prod₀ (fun j hj => (hpos j hj).2.2.2.le)
    (fun j hj => (hstep j hj).1),?_⟩
  · have hh := simplex_holder T ht (fun j => postRow p q (S j) k)
      (fun j => payRow p T.card (S j) k) (fun j hj => (hpos j hj).2.1.le)
      (fun j hj => (hpos j hj).2.2.1.le)
    apply le_trans _ hh
    unfold payRow
    rw [prod_mul_distrib,root_prod_const T ht hp]
  intro eq j hj
  exact (hstep j hj).2.mp (prod_sharp (fun j hj => (hpos j hj).2.2.2)
    (fun j hj => (hstep j hj).1) eq j hj)

omit [DecidableEq V] in
theorem grid_flat {T : Finset V} (ht : T.Nonempty) (S : V → Finset V) (k : V → ℝ)
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ j ∈ T, ∀ l ∈ T, S j = S l)
    (hk : ∀ j ∈ T, ∀ i ∈ S j, k i = T.card) :
    (∏ j ∈ T, postRow p q (S j) k)+p*(∏ j ∈ T, ∏ i ∈ S j, (1+p)^(1/k i)) =
      ∏ j ∈ T, preRow p q T.card (S j) k := by
  have hD : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
  obtain ⟨l,hl⟩ := ht
  have hp' (g : Finset V → ℝ) : (∏ j ∈ T, g (S j)) = (g (S l))^(T.card:ℝ) := by
    rw [Real.rpow_natCast,← prod_const]
    exact prod_congr rfl fun j hj => congrArg g (hs j hj l hl)
  have h1 : (∏ j ∈ T, payRow p T.card (S j) k) = p*(∏ j ∈ T, ∏ i ∈ S j, (1+p)^(1/k i)) := by
    unfold payRow
    rw [prod_mul_distrib,root_prod_const T ⟨l,hl⟩ hp]
  have h2 := rows_pos hp hq hD (S := S l) (k := k) fun i hi => (hk l hl i hi).symm ▸ hD
  rw [← h1,hp' (fun U => postRow p q U k),hp' (fun U => payRow p T.card U k),
    hp' (fun U => preRow p q T.card U k),← row_flat_eq hp hq hD (hk l hl),midRow,
    one_div,Real.rpow_inv_rpow (add_nonneg (Real.rpow_nonneg h2.2.1.le _)
      (Real.rpow_nonneg h2.2.2.1.le _)) hD.ne']

variable {L R U T : Finset V} {i j l : V}

omit [DecidableEq V] in
theorem swap_nb (L R : Finset V) (g : V → V → ℝ) :
    (∏ j ∈ R, ∏ i ∈ nb G L j, g i j) = ∏ i ∈ L, ∏ j ∈ nb G R i, g i j := by
  simp only [nb,Finset.prod_filter]
  rw [Finset.prod_comm]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by rw [G.adj_comm]

noncomputable def rowG (L R : Finset V) (p q : ℝ) (U : Finset V) (j : V) :=
  bonus q (deg G L j) * ∏ i ∈ nb G U j, edgeVal p q (deg G L j) (deg G R i)

noncomputable def isos (L R : Finset V) (p : ℝ) := ∏ i ∈ L, bonus p (deg G R i)

noncomputable def blockG (L R : Finset V) (p q : ℝ) (U T : Finset V) :=
  isos G U R p * ∏ j ∈ T, rowG G L R p q U j

noncomputable def bound (L R : Finset V) (p q : ℝ) := blockG G L R p q L R

omit [DecidableEq V] in
theorem rowG_pos (L R : Finset V) (hp : 0 < p) (hq : 0 < q) (U : Finset V) (j : V) :
    0 < rowG G L R p q U j :=
  mul_pos (bonus_pos hq.le _) (prod_pos fun _ _ =>
    edgeVal_pos hp.le hq.le (Nat.cast_nonneg _) (Nat.cast_nonneg _))

omit [DecidableEq V] in
theorem blockG_pos (L R : Finset V) (hp : 0 < p) (hq : 0 < q) (U T : Finset V) :
    0 < blockG G L R p q U T :=
  mul_pos (prod_pos fun _ _ => bonus_pos hp.le _)
    (prod_pos fun _ _ => rowG_pos G L R hp hq U _)

omit [DecidableEq V] in
theorem blockG_swap (L R : Finset V) (p q : ℝ) (U T : Finset V) :
    blockG G L R p q U T = blockG G R L q p T U := by
  unfold blockG rowG
  rw [prod_mul_distrib,prod_mul_distrib (s := U),← mul_assoc,← mul_assoc]
  unfold isos
  rw [mul_comm (∏ i ∈ U, bonus p (deg G R i)),swap_nb G U T
    (fun i j => edgeVal p q (deg G L j) (deg G R i))]
  congr 1
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => edge_symm _ _ _ _

omit [DecidableEq V] in
theorem bound_swap (L R : Finset V) (p q : ℝ) :
    bound G L R p q = bound G R L q p := blockG_swap G _ _ _ _ _ _

noncomputable def outsideR (R : Finset V) (w : V) := R \ nb G R w

theorem outside_mem : j ∈ outsideR G R i ↔ j ∈ R ∧ ¬ G.Adj i j := by
  rw [outsideR,Finset.mem_sdiff,nb_mem]
  tauto

theorem nb_outside (R : Finset V) (l i : V) :
    nb G (outsideR G R l) i = nb G R i \ nb G (nb G R l) i := by
  ext j
  simp only [nb_mem,outside_mem,Finset.mem_sdiff]
  tauto

theorem deg_split (R : Finset V) (l i : V) :
    deg G (outsideR G R l) i+deg G (nb G R l) i = deg G R i := by
  have hs := nb_mono G (nb_sub G R l) i
  rw [deg,deg,deg,nb_outside,card_sdiff_of_subset hs,Nat.sub_add_cancel (Finset.card_le_card hs)]

noncomputable def shadows (L : Finset V) (w j : V) := nb G (L.erase w) j

noncomputable def orig (L R : Finset V) (p q : ℝ) (w : V) :=
  ∏ j ∈ nb G R w, preRow p q (deg G R w) (shadows G L w j) (fun i => deg G R i)

noncomputable def firstDrop (L R : Finset V) (p q : ℝ) (w : V) :=
  ∏ j ∈ nb G R w, postRow p q (shadows G L w j) (fun i => deg G R i)

noncomputable def middle (L R : Finset V) (p q : ℝ) (w : V) :=
  ∏ j ∈ nb G R w, midRow p q (deg G R w) (shadows G L w j) (fun i => deg G R i)

noncomputable def across (L R : Finset V) (p : ℝ) (w : V) :=
  ∏ j ∈ nb G R w, ∏ i ∈ shadows G L w j, (1+p)^(1/(deg G R i:ℝ))

noncomputable def untouched (L R : Finset V) (p q : ℝ) (w : V) :=
  blockG G L R p q (L.erase w) (outsideR G R w)

theorem outside_rows (L R : Finset V) (p q : ℝ) (l : V) :
    (∏ j ∈ outsideR G R l, rowG G L R p q L j) =
      ∏ j ∈ outsideR G R l, rowG G L R p q (L.erase l) j := by
  apply prod_congr rfl
  intro j hj
  have hne := ((outside_mem G).mp hj).2
  rw [rowG,rowG,nb_erase,Finset.erase_eq_of_notMem (show l ∉ nb G L j from
    fun h => hne ((nb_mem G).mp h).2.symm)]

theorem bound_factor {l : V} (hl : l ∈ L) (hD : 0 < deg G R l) (p q : ℝ) :
    bound G L R p q = untouched G L R p q l*orig G L R p q l := by
  have hiso : isos G L R p = isos G (L.erase l) R p := by
    unfold isos
    rw [← Finset.mul_prod_erase L _ hl,bonus,ite_eq_right hD.ne',one_mul]
  have he (j) (hj : j ∈ nb G R l) : rowG G L R p q L j =
      preRow p q (deg G R l) (shadows G L l j) (fun i => deg G R i) := by
    have hadj := ((nb_mem G).mp hj).2
    have hd := deg_erase_adj G hl hadj
    rw [rowG,bonus,ite_eq_right (show deg G L j ≠ 0 by omega),one_mul,
        ← Finset.mul_prod_erase (nb G L j) _ ((nb_mem G).mpr ⟨hl,hadj.symm⟩),preRow,shadows]
    change _ = edgeVal p q ((deg G (L.erase l) j:ℝ)+1) _ * _
    simp only [deg,nb_erase] at hd ⊢
    simp only [← hd,Nat.cast_add,Nat.cast_one]
  rw [bound,blockG,hiso,← Finset.prod_sdiff (nb_sub G R l),← mul_assoc,
    ← show outsideR G R l = R \ nb G R l from rfl,outside_rows,prod_congr rfl he]
  rfl

theorem bound_after (L R : Finset V) (p q : ℝ) (l : V) :
    bound G (L.erase l) R p q = untouched G L R p q l*firstDrop G L R p q l := by
  have h : (∏ j ∈ outsideR G R l, rowG G (L.erase l) R p q (L.erase l) j) =
      ∏ j ∈ outsideR G R l, rowG G L R p q (L.erase l) j := by
    refine prod_congr rfl fun j hj => ?_
    unfold rowG
    rw [deg_erase_ne G ((outside_mem G).mp hj).2]
  rw [bound,blockG,← Finset.prod_sdiff (nb_sub G R l),← mul_assoc,
    ← show outsideR G R l = R \ nb G R l from rfl,h]
  rfl

noncomputable def cutRatio (L R : Finset V) (p q : ℝ) (w i : V) :=
  let T := outsideR G R w
  rowG G T L q p T i / rowG G R L q p T i

noncomputable def secondDrop (L R : Finset V) (p q : ℝ) (w : V) :=
  ∏ i ∈ L.erase w, cutRatio G L R p q w i

theorem cutRatio_pos (L R : Finset V) (hp : 0 < p) (hq : 0 < q) (w i : V) :
    0 < cutRatio G L R p q w i :=
  div_pos (rowG_pos G _ _ hq hp _ _) (rowG_pos G _ _ hq hp _ _)

theorem bound_rest (L R : Finset V) (hp : 0 < p) (hq : 0 < q) (l : V) :
    bound G (L.erase l) (outsideR G R l) p q = untouched G L R p q l*secondDrop G L R p q l := by
  let B := outsideR G R l
  have he : isos G B (L.erase l) q = isos G B L q := by
    exact prod_congr rfl fun j hj => congrArg (bonus q) (deg_erase_ne G ((outside_mem G).mp hj).2)
  have hr (i : V) : rowG G B (L.erase l) q p B i = rowG G B L q p B i := by
    unfold rowG
    congr 1
    exact prod_congr rfl fun j hj => by rw [deg_erase_ne G ((outside_mem G).mp (nb_sub G B i hj)).2]
  have h := prod_pos (s := L.erase l) (fun i _ => rowG_pos G R L hq hp B i)
  rw [bound,blockG_swap,untouched,blockG_swap G L R p q,blockG,blockG]
  dsimp [B] at he hr h
  rw [he]
  unfold secondDrop cutRatio
  simp only [hr,prod_div_distrib,mul_assoc]
  rw [mul_div_cancel₀ _ h.ne']

noncomputable def groupLimit (p q D : ℝ) (R : Finset V) (l i : V) :=
  if deg G R i = 0 then 1 else
    capCut p q D (deg G R i) (deg G (outsideR G R l) i)

noncomputable def groupShare (p : ℝ) (R : Finset V) (l i : V) :=
  ∏ _j ∈ nb G (nb G R l) i, (1+p)^(1/(deg G R i:ℝ))

theorem groupShare_across (L R : Finset V) (p : ℝ) (l : V) :
    (∏ i ∈ L.erase l, groupShare G p R l i) = across G L R p l :=
  (swap_nb G (L.erase l) (nb G R l) (fun i _ => (1+p)^(1/(deg G R i:ℝ)))).symm

theorem capCut_zero (hp : 0 < p) (hD : 0 < D) (q u : ℝ) :
    capCut p q D u 0 = 1+p := by
  rw [capCut,zero_div,Real.rpow_zero,div_one,mix,Real.rpow_zero,add_sub_cancel_left,
    one_div,Real.rpow_rpow_inv (by positivity) hD.ne']

theorem capCut_prod (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (hu : 0 < u) (hf : 0 < f) :
    (edgeVal p q D f/edgeVal p q D u)^f = capCut p q D u f := by
  have h1 := mix_pos hp.le hq.le hD.le hf.le
  have h2 := mix_pos hp.le hq.le hD.le hu.le
  rw [capCut,edgeVal,edgeVal,Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_mul h1.le,← Real.rpow_mul h2.le,
    show 1/(f*D)*f = 1/D by field_simp,show 1/(u*D)*f = f/(u*D) by ring]

omit [DecidableEq V] in
theorem row_bare {U : Finset V} (T : Finset V) (p q : ℝ) (i : V) (h : deg G U i = 0) :
    rowG G U T q p U i = 1+p := by
  rw [rowG,h,bonus,Finset.card_eq_zero.mp (show (nb G U i).card = 0 from h)]
  simp

theorem cut_zero (L R : Finset V) (p q : ℝ) (l i : V) (h : deg G (outsideR G R l) i = 0) :
    cutRatio G L R p q l i = (1+p)/bonus p (deg G R i) := by
  rw [cutRatio,row_bare G L p q i h,rowG,Finset.card_eq_zero.mp (show
    (nb G (outsideR G R l) i).card = 0 from h),Finset.prod_empty,mul_one]

def topLeft (L R : Finset V) (w : V) :=
  w ∈ L ∧ 0 < deg G R w ∧ (∀ i ∈ L, deg G R i ≤ deg G R w) ∧
    (∀ j ∈ R, deg G L j ≤ deg G R w)

theorem cut_limit (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l) (hi : i ∈ L) :
    cutRatio G L R p q l i ≤ groupLimit G p q (deg G R l) R l i := by
  have hd := hl.2.1
  have hu := deg_mono G (show outsideR G R l ⊆ R from Finset.sdiff_subset) i
  by_cases hf : deg G (outsideR G R l) i = 0
  · rw [cut_zero G L R p q l i hf,groupLimit,hf,Nat.cast_zero,bonus,capCut_zero hp (by positivity)]
    split
    · rw [div_self (by positivity)]
    rw [div_one]
  have hf' := Nat.pos_of_ne_zero hf
  have hu' := hf'.trans_le hu
  rw [groupLimit,ite_eq_right hu'.ne',← capCut_prod hp hq (by positivity) (by positivity)
    (by positivity),Real.rpow_natCast,cutRatio,rowG,rowG,bonus,bonus,
    ite_eq_right hf,ite_eq_right hu'.ne',one_mul,one_mul,← prod_div_distrib,
    show deg G (outsideR G R l) i = (nb G (outsideR G R l) i).card from rfl,← prod_const]
  refine Finset.prod_le_prod₀ (fun j _ => (div_pos
    (edgeVal_pos hq.le hp.le (by positivity) (by positivity))
    (edgeVal_pos hq.le hp.le (by positivity) (by positivity))).le) ?_
  intro j hj
  obtain ⟨hB,hadj⟩ := (nb_mem G).mp hj
  have hpr := (outside_mem G).mp hB
  have hj' := deg_pos G hi hadj.symm
  rw [edge_symm q p,edge_symm q p]
  exact prove_claim_17 (deg G (outsideR G R l) i) (deg G R i) p q (by positivity) (by exact_mod_cast hu) hp.le hq.le
    (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      (by exact_mod_cast hl.2.2.2 j hpr.1)

theorem groupShare_exp (hp : 0 < p) (R : Finset V) (l i : V) (hu : 0 < deg G R i) :
    groupShare G p R l i = (1+p)^(1-(deg G (outsideR G R l) i:ℝ)/deg G R i) := by
  have h := congrArg (fun x : ℕ => (x:ℝ)) (deg_split G R l i)
  rw [Nat.cast_add] at h
  rw [groupShare,prod_const,rpow_prod_count (by positivity)]
  congr 1
  change 1/(deg G R i:ℝ)*(deg G (nb G R l) i:ℝ) = _
  field_simp
  linarith

theorem limit_share (hp : 0 < p) (hq : 0 < q) (hd : 0 < D) (R : Finset V) (l i : V) :
    groupLimit G p q D R l i ≤ groupShare G p R l i ∧
    (groupLimit G p q D R l i = groupShare G p R l i ↔
      deg G (outsideR G R l) i = 0 ∨ deg G (nb G R l) i = 0) := by
  have h := deg_split G R l i
  by_cases hu : deg G R i = 0
  · have h1 : deg G (nb G R l) i = 0 := by omega
    simp [groupLimit,hu,groupShare,Finset.card_eq_zero.mp (show (nb G (nb G R l) i).card = 0 from h1),h1]
  have hu' := Nat.pos_of_ne_zero hu
  have hle : deg G (outsideR G R l) i ≤ deg G R i := by omega
  have hh := (prove_claim_28 p q D _ (deg G (outsideR G R l) i) hp hq hd
    (by positivity : 0 < (deg G R i:ℝ)) (by positivity) (by exact_mod_cast hle)).2.2
  rw [groupLimit,ite_eq_right hu,groupShare_exp G hp R l i hu']
  refine ⟨hh.1,hh.2.trans ?_⟩
  norm_cast
  omega

theorem cut_share_eq (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l) (hi : i ∈ L) :
    cutRatio G L R p q l i = groupShare G p R l i ↔
      deg G (outsideR G R l) i = 0 ∨ deg G (nb G R l) i = 0 := by
  have hd := hl.2.1
  have hlim := limit_share G hp hq (by positivity : 0 < (deg G R l:ℝ)) R l i
  constructor
  · exact fun he => hlim.2.mp (le_antisymm hlim.1 (he.symm.trans_le (cut_limit G hp hq hl hi)))
  intro he
  rw [← hlim.2.mpr he]
  rcases he with h|h
  · rw [cut_zero G L R p q l i h,groupLimit,h,Nat.cast_zero,bonus,capCut_zero hp (by positivity)]
    split
    · rw [div_self (by positivity)]
    rw [div_one]
  have hn := Finset.card_eq_zero.mp (show (nb G (nb G R l) i).card = 0 from h)
  have hd' : deg G (outsideR G R l) i = deg G R i := by
    simpa [h] using deg_split G R l i
  rw [hlim.2.mpr (Or.inr h),groupShare,hn,Finset.prod_empty,cutRatio,rowG,rowG,hd']
  exact div_self (rowG_pos G R L hq hp _ i).ne'

noncomputable def cutTop (L R : Finset V) (p q : ℝ) (l : V) :=
  ∏ i ∈ L.erase l, groupLimit G p q (deg G R l) R l i

theorem cut_chain (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l) :
    secondDrop G L R p q l ≤ cutTop G L R p q l ∧
    cutTop G L R p q l ≤ across G L R p l ∧
    (secondDrop G L R p q l = across G L R p l ↔
      ∀ i ∈ L.erase l, deg G (outsideR G R l) i = 0 ∨ deg G (nb G R l) i = 0) := by
  have hd := hl.2.1
  have hh (i) (_hi : i ∈ L.erase l) := (limit_share G hp hq
    (by positivity : 0 < (deg G R l:ℝ)) R l i).1
  have hp' (i) (_hi : i ∈ L.erase l) := cutRatio_pos G L R hp hq l i
  have h1 (i) (hi : i ∈ L.erase l) := cut_limit G hp hq hl (Finset.mem_erase.mp hi).2
  rw [← groupShare_across]
  refine ⟨Finset.prod_le_prod₀ (fun i hi => (hp' i hi).le) h1,Finset.prod_le_prod₀
    (fun i hi => (hp' i hi).le.trans (h1 i hi)) hh,?_⟩
  constructor
  · intro he i hi
    exact (cut_share_eq G hp hq hl (Finset.mem_erase.mp hi).2).mp
      (prod_sharp hp' (fun i hi => (h1 i hi).trans (hh i hi)) he i hi)
  intro h
  exact prod_congr rfl fun i hi => (cut_share_eq G hp hq hl (Finset.mem_erase.mp hi).2).mpr (h i hi)

def sameBlockAt (L R : Finset V) (w : V) : Prop :=
  ∀ j ∈ nb G R w, ∀ i ∈ nb G L j, nb G R i = nb G R w

theorem shadows_mem : i ∈ shadows G L l j ↔ i ≠ l ∧ i ∈ L ∧ G.Adj j i := by
  rw [shadows,nb_mem,Finset.mem_erase,and_assoc]

theorem grid_chain (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l) :
    firstDrop G L R p q l+p*across G L R p l ≤ middle G L R p q l ∧
    middle G L R p q l ≤ orig G L R p q l ∧
    (middle G L R p q l = orig G L R p q l →
      ∀ j ∈ nb G R l, ∀ i ∈ shadows G L l j, deg G R i = deg G R l) := by
  have hD : (nb G R l).Nonempty := Finset.card_pos.mp hl.2.1
  have hh := grid_holder hD (shadows G L l) (fun i => (deg G R i:ℝ)) hp hq
    (fun j hj => by
      obtain ⟨hr,ha⟩ := (nb_mem G).mp hj
      have h := (deg_erase_adj G hl.1 ha).trans_le (hl.2.2.2 j hr)
      change ((deg G (L.erase l) j:ℝ))+1 ≤ (deg G R l:ℝ)
      exact_mod_cast h)
    (fun j hj i hi => by
      have hr := ((nb_mem G).mp hj).1
      obtain ⟨_,hL,ha⟩ := (shadows_mem G).mp hi
      have he := deg_pos G hr ha.symm
      change _ ≤ _ ∧ (deg G R i : ℝ) ≤ (deg G R l:ℝ)
      exact ⟨by exact_mod_cast he,by exact_mod_cast hl.2.2.1 i hL⟩)
  exact ⟨hh.1,hh.2.1,fun he j hj i hi => Nat.cast_injective (R := ℝ) (hh.2.2 he j hj i hi)⟩

theorem local_iff (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l) :
    firstDrop G L R p q l + p*secondDrop G L R p q l = orig G L R p q l ↔ sameBlockAt G L R l := by
  obtain ⟨h1,h2,h3⟩ := cut_chain G hp hq hl
  obtain ⟨h4,h5,h6⟩ := grid_chain G hp hq hl
  have h7 := add_le_add_right (mul_le_mul_of_nonneg_left (h1.trans h2) hp.le)
    (firstDrop G L R p q l)
  constructor
  · intro he j hj i hi
    have he' := h6 (le_antisymm h5 (he.symm.trans_le (h7.trans h4)))
    have h8 := h3.mp (le_antisymm (h1.trans h2) (le_of_mul_le_mul_left
      (le_of_add_le_add_left ((h4.trans h5).trans_eq he.symm)) hp))
    by_cases hh : i = l
    · rw [hh]
    obtain ⟨hi',ha⟩ := (nb_mem G).mp hi
    have hd := he' j hj i ((shadows_mem G).mpr ⟨hh,hi',ha⟩)
    have hz := (h8 i (Finset.mem_erase.mpr ⟨hh,hi'⟩)).resolve_right (deg_pos G hj ha.symm).ne'
    refine Finset.eq_of_subset_of_card_le ?_ hd.symm.le
    intro x hx
    have hr := ((nb_mem G).mp hx).1
    by_contra hn
    have hm := (outside_mem G).mpr ⟨hr,fun h => hn ((nb_mem G).mpr ⟨hr,h⟩)⟩
    exact (deg_pos G hm ((nb_mem G).mp hx).2).ne' hz
  intro he
  have hcut : ∀ i ∈ L.erase l, deg G (outsideR G R l) i = 0 ∨ deg G (nb G R l) i = 0 := by
    intro i hi
    by_cases hz : deg G (nb G R l) i = 0
    · exact Or.inr hz
    left
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨hj',ha⟩ := (nb_mem G).mp hj
    have hi' := he j hj' i ((nb_mem G).mpr ⟨(Finset.mem_erase.mp hi).2,ha.symm⟩)
    by_contra h
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨hx',ha'⟩ := (nb_mem G).mp hx
    have hn : x ∈ nb G R i := (nb_mem G).mpr ⟨((outside_mem G).mp hx').1,ha'⟩
    rw [hi'] at hn
    exact ((outside_mem G).mp hx').2 ((nb_mem G).mp hn).2
  rw [h3.mpr hcut]
  apply grid_flat (Finset.card_pos.mp hl.2.1) (shadows G L l) (fun i => deg G R i) hp hq
  · have hsub (j) (hj : j ∈ nb G R l) (x) (hx : x ∈ nb G R l) :
        shadows G L l j ⊆ shadows G L l x := by
      intro i hi
      obtain ⟨h1',h2',h3'⟩ := (shadows_mem G).mp hi
      have h := he j hj i ((nb_mem G).mpr ⟨h2',h3'⟩)
      rw [← h] at hx
      exact (shadows_mem G).mpr ⟨h1',h2',((nb_mem G).mp hx).2.symm⟩
    exact fun j hj x hx => Finset.Subset.antisymm (hsub j hj x hx) (hsub x hx j hj)
  intro j hj i hi
  obtain ⟨_,hL,ha⟩ := (shadows_mem G).mp hi
  rw [deg,he j hj i ((nb_mem G).mpr ⟨hL,ha⟩)]

theorem local_bound (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l) :
    firstDrop G L R p q l + p*secondDrop G L R p q l ≤ orig G L R p q l := by
  obtain ⟨h1,h2,_⟩ := cut_chain G hp hq hl
  obtain ⟨h4,h5,_⟩ := grid_chain G hp hq hl
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (h1.trans h2) hp.le) _).trans (h4.trans h5)

def claim_30 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (L R : Finset V) (w : V) (p q : ℝ),
    0 < p → 0 < q → topLeft G L R w →
    bound G L R p q = untouched G L R p q w*orig G L R p q w ∧
    bound G (L.erase w) R p q = untouched G L R p q w*firstDrop G L R p q w ∧
    bound G (L.erase w) (outsideR G R w) p q = untouched G L R p q w*secondDrop G L R p q w ∧
    0 < untouched G L R p q w

theorem prove_claim_30 : claim_30 := by
  intro V _ G L R w p q hp hq hw
  exact ⟨bound_factor G hw.1 hw.2.1 p q,bound_after G L R p q w,bound_rest G L R hp hq w,
    blockG_pos G _ _ hp hq _ _⟩

def claim_31 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (L R : Finset V) (w : V) (p q : ℝ),
    0 < p → 0 < q → topLeft G L R w →
    secondDrop G L R p q w ≤ cutTop G L R p q w ∧ cutTop G L R p q w ≤ across G L R p w ∧
    firstDrop G L R p q w+p*across G L R p w ≤ orig G L R p q w ∧
    firstDrop G L R p q w+p*cutTop G L R p q w ≤ orig G L R p q w ∧
    firstDrop G L R p q w+p*secondDrop G L R p q w ≤ orig G L R p q w

theorem prove_claim_31 : claim_31 := by
  intro V _ G L R w p q hp hq hw
  obtain ⟨h1,h2,_⟩ := cut_chain G hp hq hw
  obtain ⟨h3,h4,_⟩ := grid_chain G hp hq hw
  exact ⟨h1,h2,h3.trans h4,(add_le_add_right (mul_le_mul_of_nonneg_left h2 hp.le) _).trans
    (h3.trans h4),local_bound G hp hq hw⟩

def claim_32 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (L R : Finset V) (w : V) (p q : ℝ),
    0 < p → 0 < q → topLeft G L R w →
    firstDrop G L R p q w+p*across G L R p w ≤ middle G L R p q w ∧
    middle G L R p q w ≤ orig G L R p q w ∧
    (firstDrop G L R p q w+p*secondDrop G L R p q w = orig G L R p q w ↔ sameBlockAt G L R w)

theorem prove_claim_32 : claim_32 := by
  intro V _ G L R w p q hp hq hw
  obtain ⟨h1,h2,_⟩ := grid_chain G hp hq hw
  exact ⟨h1,h2,local_iff G hp hq hw⟩

def claim_33 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (L R : Finset V) (w : V) (p q : ℝ),
    0 < p → 0 < q → topLeft G L R w →
    let rhs := bound G (L.erase w) R p q+p*bound G (L.erase w) (outsideR G R w) p q
    bound G L R p q ≥ rhs ∧ (bound G L R p q = rhs ↔ sameBlockAt G L R w)

theorem prove_claim_33 : claim_33 := by
  intro V _ G L R w p q hp hq hw
  obtain ⟨h1,h2,h3,h4⟩ := prove_claim_30 V G L R w p q hp hq hw
  dsimp only
  rw [h1,h2,h3,mul_left_comm p,← mul_add,mul_right_inj' h4.ne',eq_comm]
  exact ⟨mul_le_mul_of_nonneg_left (local_bound G hp hq hw) h4.le,local_iff G hp hq hw⟩

def bigraph (L R : Finset V) : Prop :=
  Disjoint L R ∧ stableIn G L ∧ stableIn G R

def twoWeights (L R : Finset V) (z : V → ℝ) (p q : ℝ) : Prop :=
  (∀ i ∈ L, z i = p) ∧ ∀ j ∈ R, z j = q

def threeStep (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj a d

omit [DecidableEq V] in
theorem three_sub (h : U ⊆ L) (ht : threeStep G L) : threeStep G U :=
  fun a ha b hb c hc d hd => ht a (h ha) b (h hb) c (h hc) d (h hd)

omit [DecidableEq V] in
theorem three_nb {S : Finset V} (h : threeStep G S) (hi : i ∈ S) (hj : j ∈ S) (hl : l ∈ S)
    (hij : G.Adj i j) (hjl : G.Adj j l) : nb G S i = nb G S l := by
  ext v
  simp only [nb_mem]
  exact ⟨fun hv => ⟨hv.1,h l hl j hj i hi v hv.1 hjl.symm hij.symm hv.2⟩,
    fun hv => ⟨hv.1,h i hi j hj l hl v hv.1 hij hjl hv.2⟩⟩

omit [DecidableEq V] in
theorem bi_swap (h : bigraph G L R) : bigraph G R L := ⟨h.1.symm,h.2.2,h.2.1⟩

omit [DecidableEq V] in
theorem stable_sub (h : U ⊆ L) (hs : stableIn G L) : stableIn G U :=
  fun i hi j hj => hs i (h hi) j (h hj)

omit [DecidableEq V] in
theorem bi_sub (h : bigraph G L R) (hu : U ⊆ L) (ht : T ⊆ R) : bigraph G U T :=
  ⟨Disjoint.mono hu ht h.1,stable_sub G hu h.2.1,stable_sub G ht h.2.2⟩

theorem nb_left (h : bigraph G L R) (hi : i ∈ L) : nb G (L ∪ R) i = nb G R i := by
  ext v
  simp only [nb_mem,Finset.mem_union]
  exact ⟨fun h' => ⟨h'.1.resolve_left fun hv => h.2.1 i hi v hv h'.2,h'.2⟩,
    fun h' => ⟨Or.inr h'.1,h'.2⟩⟩

theorem nb_right (h : bigraph G L R) (hi : i ∈ R) : nb G (L ∪ R) i = nb G L i := by
  rw [Finset.union_comm]
  exact nb_left G (bi_swap G h) hi

theorem bi_rest (h : bigraph G L R) (hl : l ∈ L) :
    restV G (L ∪ R) l = L.erase l ∪ outsideR G R l := by
  have hne := Finset.disjoint_left.mp h.1 hl
  ext i
  simp only [rest_mem,Finset.mem_union,Finset.mem_erase,outside_mem]
  constructor
  · rintro ⟨hi|hi,hn,ha⟩
    · exact Or.inl ⟨hn,hi⟩
    exact Or.inr ⟨hi,ha⟩
  rintro (⟨hn,hi⟩|⟨hi,hn⟩)
  · exact ⟨Or.inl hi,hn,h.2.1 l hl i hi⟩
  exact ⟨Or.inr hi,fun he => hne (he ▸ hi),hn⟩

theorem bi_erase (h : bigraph G L R) (hl : l ∈ L) :
    (L ∪ R).erase l = L.erase l ∪ R := by
  rw [Finset.erase_union_distrib,Finset.erase_eq_of_notMem (Finset.disjoint_left.mp h.1 hl)]

theorem top_left (h : bigraph G L R) (hl : l ∈ L)
    (hm : maximumAt G (L ∪ R) l) (hD : 0 < deg G (L ∪ R) l) : topLeft G L R l := by
  have h1 : deg G (L ∪ R) l = deg G R l := congrArg Finset.card (nb_left G h hl)
  rw [h1] at hD
  refine ⟨hl,hD,?_,?_⟩
  · exact fun i hi => (deg_mono G Finset.subset_union_right i).trans
      ((hm.2 i (Finset.mem_union_left R hi)).trans_eq h1)
  exact fun j hj => (deg_mono G Finset.subset_union_left j).trans
    ((hm.2 j (Finset.mem_union_right L hj)).trans_eq h1)

theorem center_iff (h : bigraph G L R) (hl : l ∈ L) :
    sameBlockAt G L R l ↔ sameBlockAt G (L ∪ R) (L ∪ R) l := by
  unfold sameBlockAt
  rw [nb_left G h hl]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [nb_right G h (nb_sub G R l hj)]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [nb_left G h (nb_sub G L j hi)]

omit [DecidableEq V] in
theorem three_center {S : Finset V} (hs : threeStep G S) (hl : l ∈ S) : sameBlockAt G S S l := by
  intro j hj i hi
  obtain ⟨hj',h1⟩ := (nb_mem G).mp hj
  obtain ⟨hi',h2⟩ := (nb_mem G).mp hi
  exact three_nb G hs hi' hj' hl h2.symm h1.symm

theorem center_three {S : Finset V} (hc : sameBlockAt G S S l) (he : threeStep G (S.erase l)) :
    threeStep G S := by
  have h (i j) (hi : i ∈ S) (hj : j ∈ S) (h1 : G.Adj l i) (h2 : G.Adj i j) :
      nb G S j = nb G S l := hc i ((nb_mem G).mpr ⟨hi,h1⟩) j ((nb_mem G).mpr ⟨hj,h2⟩)
  intro a ha b hb c hc' d hd h1 h2 h3
  by_cases h4 : a = l
  · subst a
    have ht := h b c hb hc' h1 h2
    exact ((nb_mem G).mp (ht ▸ ((nb_mem G).mpr ⟨hd,h3⟩) : d ∈ nb G S l)).2
  by_cases h5 : b = l
  · subst b
    have ht := h c d hc' hd h2 h3
    exact ((nb_mem G).mp (ht.symm ▸ ((nb_mem G).mpr ⟨ha,h1.symm⟩) : a ∈ nb G S d)).2.symm
  by_cases h6 : c = l
  · subst c
    have ht := h b a hb ha h2.symm h1.symm
    exact ((nb_mem G).mp (ht.symm ▸ ((nb_mem G).mpr ⟨hd,h3⟩) : d ∈ nb G S a)).2
  by_cases h7 : d = l
  · subst d
    have ht := h c b hc' hb h3.symm h2.symm
    exact ((nb_mem G).mp (ht ▸ ((nb_mem G).mpr ⟨ha,h1.symm⟩) : a ∈ nb G S l)).2.symm
  exact he a (Finset.mem_erase.mpr ⟨h4,ha⟩) b (Finset.mem_erase.mpr ⟨h5,hb⟩)
    c (Finset.mem_erase.mpr ⟨h6,hc'⟩) d (Finset.mem_erase.mpr ⟨h7,hd⟩) h1 h2 h3

omit [DecidableEq V] in
theorem part_stable {S : Finset V} (h : stableIn G S) (z : V → ℝ) :
    part G S z = ∏ i ∈ S, (1+z i) := by
  rw [part,Finset.prod_one_add]
  exact sum_congr rfl fun _ hT => by rw [ite_eq_left (stable_sub G (mem_powerset.mp hT) h)]

theorem bi_stable {z : V → ℝ} (h : bigraph G L R) (hz : twoWeights L R z p q)
    (hs : stableIn G (L ∪ R)) : part G (L ∪ R) z = bound G L R p q := by
  have h1 (i) (hi : i ∈ L) : deg G R i = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
      hs i (Finset.mem_union_left _ hi) j (Finset.mem_union_right _ ((nb_mem G).mp hj).1)
        ((nb_mem G).mp hj).2)
  have h2 (j) (hj : j ∈ R) : deg G L j = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      hs j (Finset.mem_union_right _ hj) i (Finset.mem_union_left _ ((nb_mem G).mp hi).1)
        ((nb_mem G).mp hi).2)
  rw [part_stable G hs,Finset.prod_union h.1,bound,blockG]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => by
    rw [hz.1 i hi,h1 i hi,bonus];simp) (prod_congr rfl fun j hj => by
    rw [hz.2 j hj,row_bare G R q p j (h2 j hj)])

def biResult (L R : Finset V) (z : V → ℝ) (p q : ℝ) : Prop :=
  part G (L ∪ R) z ≤ bound G L R p q ∧ (part G (L ∪ R) z = bound G L R p q ↔ threeStep G (L ∪ R))

def biInduct (S : Finset V) : Prop :=
  ∀ (L R : Finset V) (z : V → ℝ) (p q : ℝ), L ∪ R = S →
    bigraph G L R → twoWeights L R z p q → 0 < p → 0 < q → biResult G L R z p q

theorem biResult_swap {z : V → ℝ} (h : biResult G R L z q p) : biResult G L R z p q := by
  rwa [biResult,Finset.union_comm,bound_swap]

theorem bi_ind_step {z : V → ℝ} (h : bigraph G L R) (hz : twoWeights L R z p q)
    (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l)
    (ih : ∀ S, S ⊂ L ∪ R → biInduct G S) : biResult G L R z p q := by
  have hls := Finset.mem_union_left R hl.1
  have hs := Finset.erase_ssubset hls
  have ht : restV G (L ∪ R) l ⊂ L ∪ R :=
    (Finset.ssubset_iff_of_subset (show restV G (L ∪ R) l ⊆ L ∪ R from Finset.sdiff_subset)).mpr
      ⟨l,hls,fun h' => ((rest_mem G).mp h').2.1 rfl⟩
  have h1 := ih _ hs (L.erase l) R z p q (bi_erase G h hl.1).symm
    (bi_sub G h (Finset.erase_subset _ _) (Finset.Subset.refl _))
      ⟨fun i hi => hz.1 i (Finset.mem_erase.mp hi).2,hz.2⟩ hp hq
  have h2 := ih _ ht (L.erase l) (outsideR G R l) z p q (bi_rest G h hl.1).symm
    (bi_sub G h (Finset.erase_subset _ _) Finset.sdiff_subset)
      ⟨fun i hi => hz.1 i (Finset.mem_erase.mp hi).2,fun j hj => hz.2 j ((outside_mem G).mp hj).1⟩ hp hq
  rw [biResult,← bi_erase G h hl.1] at h1
  rw [biResult,← bi_rest G h hl.1] at h2
  obtain ⟨h3,h4⟩ := prove_claim_33 V G L R l p q hp hq hl
  have h5 := add_le_add h1.1 (mul_le_mul_of_nonneg_left h2.1 hp.le)
  rw [biResult,part_recur G hls,hz.1 l hl.1]
  refine ⟨h5.trans h3,?_,?_⟩
  · intro eq
    have e := h4.mp (le_antisymm (eq.symm.trans_le h5) h3)
    apply center_three G ((center_iff G h hl.1).mp e)
    apply h1.2.mp
    exact h1.1.eq_or_lt.resolve_right fun hlt =>
      (add_lt_add_of_lt_of_le hlt (mul_le_mul_of_nonneg_left h2.1 hp.le)).ne
        (eq.trans (h4.mpr e))
  intro ht'
  have e := (center_iff G h hl.1).mpr (three_center G ht' hls)
  rw [h1.2.mpr (three_sub G (Finset.erase_subset _ _) ht'),
    h2.2.mpr (three_sub G Finset.sdiff_subset ht')]
  exact (h4.mpr e).symm

theorem bi_all (S : Finset V) : biInduct G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro L R z p q hS h hz hp hq
    subst S
    by_cases hs : stableIn G (L ∪ R)
    · have hh := bi_stable G h hz hs
      exact ⟨hh.le,fun _ a ha b hb _ _ _ _ he => False.elim (hs a ha b hb he),fun _ => hh⟩
    unfold stableIn at hs
    push Not at hs
    obtain ⟨i,hi,j,hj,hij⟩ := hs
    obtain ⟨l,hl,hm⟩ := Finset.exists_max_image (L ∪ R) (deg G (L ∪ R)) ⟨i,hi⟩
    have hd := (deg_pos G hj hij).trans_le (hm i hi)
    rcases Finset.mem_union.mp hl with h'|h'
    · exact bi_ind_step G h hz hp hq (top_left G h h' ⟨hl,hm⟩ hd) ih
    apply biResult_swap
    rw [Finset.union_comm] at hd hl hm ih
    exact bi_ind_step G (bi_swap G h) ⟨hz.2,hz.1⟩ hq hp
      (top_left G (bi_swap G h) h' ⟨hl,hm⟩ hd) ih

def claim_34 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (L R : Finset V) (z : V → ℝ)
    (p q : ℝ), bigraph G L R → twoWeights L R z p q → 0 < p → 0 < q →
    (∀ w ∈ L, part G (L ∪ R) z = part G (L.erase w ∪ R) z +
      p*part G (L.erase w ∪ outsideR G R w) z) ∧
    part G (L ∪ R) z ≤ bound G L R p q ∧
    (part G (L ∪ R) z = bound G L R p q ↔ threeStep G (L ∪ R))

theorem prove_claim_34 : claim_34 := by
  intro V _ G L R z p q h hz hp hq
  refine ⟨?_,bi_all G _ L R z p q rfl h hz hp hq⟩
  intro w hw
  rw [part_recur G (Finset.mem_union_left R hw),hz.1 w hw,bi_erase G h hw,bi_rest G h hw]

def noIso (S : Finset V) : Prop := ∀ i ∈ S, 0 < deg G S i

def sides (S A B : Finset V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
  (∀ i ∈ A, nb G S i = B) ∧ (∀ j ∈ B, nb G S j = A)

def bicliqueDecomp (S : Finset V) (cond : Finset V → Finset V → Prop) : Prop :=
  ∃ P : Finset (Finset V), P.biUnion id = S ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧
    ∀ C ∈ P, ∃ A B, C = A ∪ B ∧ sides G S A B ∧ cond A B

omit [DecidableEq V] in
theorem sides_swap {S : Finset V} (h : sides G S L R) : sides G S R L :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2,h.2.2.2.1⟩

theorem sides_at {S C : Finset V} {x : V} (h : sides G S L R)
    (he : C = L ∪ R) (hx : x ∈ C) :
    ∃ A B : Finset V, x ∈ A ∧ C = A ∪ B ∧ sides G S A B := by
  subst C
  rcases Finset.mem_union.mp hx with hx|hx
  · exact ⟨L,R,hx,rfl,h⟩
  exact ⟨R,L,hx,Finset.union_comm _ _,sides_swap G h⟩

theorem sides_unique {S C E : Finset V} {x : V} (h : sides G S L R)
    (h' : sides G S U T) (he : C = L ∪ R) (he' : E = U ∪ T) (hx : x ∈ C) (hy : x ∈ E) :
    C = E := by
  obtain ⟨A,B,hA,rfl,hAB⟩ := sides_at G h he hx
  obtain ⟨P,Q,hP,rfl,hPQ⟩ := sides_at G h' he' hy
  have hh := (hAB.2.2.2.1 x hA).symm.trans (hPQ.2.2.2.1 x hP)
  subst Q
  obtain ⟨y,hy⟩ := hAB.2.1
  rw [(hAB.2.2.2.2 y hy).symm.trans (hPQ.2.2.2.2 y hy)]

omit [DecidableEq V] in
theorem three_sides {S : Finset V} (h : threeStep G S) (hi : i ∈ S)
    (hj : j ∈ S) (hij : G.Adj i j) : sides G S (nb G S j) (nb G S i) := by
  have h1 (u) (hu : u ∈ nb G S j) : nb G S u = nb G S i :=
    three_nb G h (nb_sub G _ _ hu) hj hi ((nb_mem G).mp hu).2.symm hij.symm
  have h2 (v) (hv : v ∈ nb G S i) : nb G S v = nb G S j :=
    three_nb G h (nb_sub G _ _ hv) hi hj ((nb_mem G).mp hv).2.symm hij
  refine ⟨⟨i,(nb_mem G).mpr ⟨hi,hij.symm⟩⟩,⟨j,(nb_mem G).mpr ⟨hj,hij⟩⟩,?_,h1,h2⟩
  exact Finset.disjoint_left.mpr fun u hu h' => center_out G _ u (by rwa [h1 u hu])

theorem bi_decomp_iff {S : Finset V} (hs : noIso G S) (cond : Finset V → Finset V → Prop)
    (hc : ∀ A B, sides G S A B → cond A B) :
    bicliqueDecomp G S cond ↔ threeStep G S := by
  constructor
  · rintro ⟨P,hP,_,hp⟩ a ha b hb c hc' d hd h1 h2 h3
    obtain ⟨C,hC,hCa⟩ := Finset.mem_biUnion.mp (hP.symm ▸ ha : a ∈ P.biUnion id)
    obtain ⟨A,B,he,hs',_⟩ := hp C hC
    obtain ⟨L,R,ha',_,hLR⟩ := sides_at G hs' he hCa
    have hb' : b ∈ R := by rw [← hLR.2.2.2.1 a ha'];exact (nb_mem G).mpr ⟨hb,h1⟩
    have hc'' : c ∈ L := by rw [← hLR.2.2.2.2 b hb'];exact (nb_mem G).mpr ⟨hc',h2⟩
    have h' : d ∈ nb G S a := by rw [hLR.2.2.2.1 a ha',← hLR.2.2.2.1 c hc''];exact (nb_mem G).mpr ⟨hd,h3⟩
    exact ((nb_mem G).mp h').2
  intro h
  let P := (S.powerset).filter (fun C => ∃ A B, C = A ∪ B ∧ sides G S A B)
  refine ⟨P,?_,?_,?_⟩
  · ext a
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨C,hC,ha⟩
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1 ha
    intro ha
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (hs a ha)
    obtain ⟨hb',he⟩ := (nb_mem G).mp hb
    have h' := three_sides G h ha hb' he
    exact ⟨nb G S b ∪ nb G S a,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset (nb_sub G _ _) (nb_sub G _ _)),_,_,rfl,h'⟩,
      Finset.mem_union_left _ ((nb_mem G).mpr ⟨ha,he.symm⟩)⟩
  · intro C hC E hE hne
    obtain ⟨A,B,he,h1⟩ := (Finset.mem_filter.mp hC).2
    obtain ⟨U,T,ht,h2⟩ := (Finset.mem_filter.mp hE).2
    exact Finset.disjoint_left.mpr fun _ ha hb => hne (sides_unique G h1 h2 he ht ha hb)
  intro C hC
  obtain ⟨A,B,he,h'⟩ := (Finset.mem_filter.mp hC).2
  exact ⟨A,B,he,h',hc A B h'⟩

noncomputable def bigPoly (L R : Finset V) (p q : ℝ) :=
  ∑ I ∈ (L ∪ R).powerset.filter (stableIn G), p^(I ∩ L).card*q^(I ∩ R).card

noncomputable def biWeight (L : Finset V) (p q : ℝ) (i : V) := if i ∈ L then p else q

theorem biWeight_matches (h : Disjoint L R) (p q : ℝ) : twoWeights L R (biWeight L p q) p q :=
  ⟨fun _ hi => ite_eq_left hi,fun _ hj => ite_eq_right (Finset.disjoint_left.mp h.symm hj)⟩

theorem bigPoly_eq (h : Disjoint L R) (p q : ℝ) :
    bigPoly G L R p q = part G (L ∪ R) (biWeight L p q) := by
  rw [bigPoly,part,Finset.sum_filter]
  refine sum_congr rfl fun I hI => ?_
  have hs := Finset.mem_powerset.mp hI
  have h' : I.filter (fun i => i ∉ L) = I ∩ R := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_inter]
    exact ⟨fun hi => ⟨hi.1,(Finset.mem_union.mp (hs hi.1)).resolve_left hi.2⟩,
      fun hi => ⟨hi.1,Finset.disjoint_left.mp h.symm hi.2⟩⟩
  unfold biWeight
  rw [Finset.prod_ite,Finset.filter_mem_eq_inter,h',prod_const,prod_const]

noncomputable def biEdges (L R : Finset V) (p q : ℝ) :=
  ∏ i ∈ L, ∏ j ∈ nb G R i, edgeVal p q (deg G (L ∪ R) j) (deg G (L ∪ R) i)

theorem bound_noIso (h : bigraph G L R) (hs : noIso G (L ∪ R)) (p q : ℝ) :
    bound G L R p q = biEdges G L R p q := by
  have hd (i) (hi : i ∈ L) : deg G (L ∪ R) i = deg G R i := congrArg Finset.card (nb_left G h hi)
  have hj (j) (hv : j ∈ R) : deg G (L ∪ R) j = deg G L j := congrArg Finset.card (nb_right G h hv)
  have h1 : isos G L R p = 1 := Finset.prod_eq_one fun i hi => by
    rw [bonus,← hd i hi,ite_eq_right (hs i (Finset.mem_union_left _ hi)).ne']
  rw [bound,blockG,h1,one_mul,biEdges,← swap_nb G L R
    (fun i j => edgeVal p q (deg G (L ∪ R) j) (deg G (L ∪ R) i))]
  apply prod_congr rfl
  intro j hv
  rw [rowG,bonus,← hj j hv,ite_eq_right (hs j (Finset.mem_union_right _ hv)).ne',one_mul]
  exact prod_congr rfl fun i hi => by rw [hd i (nb_sub G _ _ hi)]

def claim_35 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L R : Finset V)
    (p q : ℝ), L ∪ R = univ → bigraph G L R → noIso G univ → 0 < p → 0 < q →
    bigPoly G L R p q ≤ biEdges G L R p q ∧
    (bigPoly G L R p q = biEdges G L R p q ↔ bicliqueDecomp G univ (fun _ _ => True))

theorem prove_claim_35 : claim_35 := by
  intro V _ _ G L R p q he h hs hp hq
  have hs' : noIso G (L ∪ R) := by rwa [he]
  rw [bigPoly_eq G h.1,← bound_noIso G h hs',bi_decomp_iff G hs _ (fun _ _ _ => trivial),← he]
  exact bi_all G _ L R _ p q rfl h (biWeight_matches h.1 p q) hp hq


variable {X Y : Type}

def Apart (G : SimpleGraph X) (A B : X → Bool) : Prop :=
  ∀ u v, G.Adj u v → A u = true → B v = true → False

def Stable (G : SimpleGraph X) (A : X → Bool) : Prop := Apart G A A

def BipOn (G : SimpleGraph X) (S : X → Bool) : Prop :=
  ∃ c : X → Bool, ∀ u v, G.Adj u v → S u = true → S v = true → c u ≠ c v

def joinSet (p : (X → Bool) × (X → Bool)) : X → Bool := fun v => p.1 v || p.2 v

def PairI (G : SimpleGraph X) (p : (X → Bool) × (X → Bool)) : Prop :=
  Stable G p.1 ∧ Stable G p.2

def PairJ (G : SimpleGraph X) (p : (X → Bool) × (X → Bool)) : Prop :=
  Apart G p.1 p.2 ∧ BipOn G (joinSet p)

def wtN [Fintype X] (x : X → Bool) : ℕ := ∑ v, (x v).toNat

def size2 [Fintype X] (p : (X → Bool) × (X → Bool)) : ℕ := wtN p.1 + wtN p.2

theorem bip_of_pair {G : SimpleGraph X} {p : (X → Bool) × (X → Bool)}
    (h : PairI G p) : BipOn G (joinSet p) := by
  refine ⟨p.1, ?_⟩
  intro u v uv hu hv he
  simp only [joinSet, Bool.or_eq_true] at hu hv
  by_cases ha : p.1 u = true
  · exact h.1 u v uv ha (he ▸ ha)
  · exact h.2 u v uv (hu.resolve_left ha) (hv.resolve_left (he ▸ ha))

noncomputable def side (G : SimpleGraph X) (S : X → Bool) : X → Bool :=
  if h : BipOn G S then h.choose else fun _ => false

def flipOn (c : X → Bool) (p : (X → Bool) × (X → Bool)) :
    (X → Bool) × (X → Bool) :=
  (fun v => if c v then p.2 v else p.1 v, fun v => if c v then p.1 v else p.2 v)

noncomputable def swapPair (G : SimpleGraph X) (p : (X → Bool) × (X → Bool)) :=
  flipOn (side G (joinSet p)) p

theorem flip_join (c : X → Bool) (p : (X → Bool) × (X → Bool)) :
    joinSet (flipOn c p) = joinSet p := by
  funext v
  cases h : c v <;> simp [flipOn, joinSet, h, Bool.or_comm]

theorem swap_twice (G : SimpleGraph X) : Function.Involutive (swapPair G) := by
  intro p
  unfold swapPair
  rw [flip_join]
  apply Prod.ext <;> funext v <;> cases h : side G (joinSet p) v <;> simp [flipOn,h]

theorem swap_size [Fintype X] (G : SimpleGraph X) (p : (X → Bool) × (X → Bool)) :
    size2 (swapPair G p) = size2 p := by
  simp only [size2, wtN, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  cases h : side G (joinSet p) v <;> simp [swapPair,flipOn,h,add_comm]

theorem side_ok (G : SimpleGraph X) (S : X → Bool) (h : BipOn G S) :
    ∀ u v, G.Adj u v → S u = true → S v = true → side G S u ≠ side G S v := by
  unfold side
  rw [dite_eq_left h]
  exact h.choose_spec

theorem swap_forward {G : SimpleGraph X} {p : (X → Bool) × (X → Bool)}
    (h : PairI G p) : PairJ G (swapPair G p) := by
  have hb := bip_of_pair h
  refine ⟨?_, by rw [swapPair,flip_join]; exact hb⟩
  intro u v uv hu hv
  have h1 : joinSet p u = true := by
    rw [← flip_join (side G (joinSet p)) p]
    exact by rw [joinSet,Bool.or_eq_true]; exact .inl hu
  have h2 : joinSet p v = true := by
    rw [← flip_join (side G (joinSet p)) p]
    exact by rw [joinSet,Bool.or_eq_true]; exact .inr hv
  have hn := side_ok G _ hb u v uv h1 h2
  cases a : side G (joinSet p) u <;> cases b : side G (joinSet p) v <;>
    simp [swapPair,flipOn,a,b] at hn hu hv
  · exact h.1 u v uv hu hv
  · exact h.2 u v uv hu hv

theorem swap_backward {G : SimpleGraph X} {p : (X → Bool) × (X → Bool)}
    (h : PairJ G p) : PairI G (swapPair G p) := by
  constructor
  · intro u v uv hu hv
    have h1 : joinSet p u = true := by
      rw [← flip_join (side G (joinSet p)) p]
      exact by rw [joinSet,Bool.or_eq_true]; exact .inl hu
    have h2 : joinSet p v = true := by
      rw [← flip_join (side G (joinSet p)) p]
      exact by rw [joinSet,Bool.or_eq_true]; exact .inl hv
    have hn := side_ok G _ h.2 u v uv h1 h2
    cases a : side G (joinSet p) u <;> cases b : side G (joinSet p) v <;>
      simp [swapPair,flipOn,a,b] at hn hu hv
    · exact h.1 u v uv hu hv
    · exact h.1 v u uv.symm hv hu
  · intro u v uv hu hv
    have h1 : joinSet p u = true := by
      rw [← flip_join (side G (joinSet p)) p]
      exact by rw [joinSet,Bool.or_eq_true]; exact .inr hu
    have h2 : joinSet p v = true := by
      rw [← flip_join (side G (joinSet p)) p]
      exact by rw [joinSet,Bool.or_eq_true]; exact .inr hv
    have hn := side_ok G _ h.2 u v uv h1 h2
    cases a : side G (joinSet p) u <;> cases b : side G (joinSet p) v <;>
      simp [swapPair,flipOn,a,b] at hn hu hv
    · exact h.1 v u uv.symm hv hu
    · exact h.1 u v uv hu hv

def crossG (R : X → Y → Prop) : SimpleGraph (X ⊕ Y) where
  Adj a b := match a, b with
    | .inl i, .inr j => R i j
    | .inr j, .inl i => R i j
    | _, _ => False
  symm := by constructor; intro x y; cases x <;> cases y <;> exact id
  loopless := by constructor; intro x; cases x <;> exact id

def cover (G : SimpleGraph X) := crossG G.Adj

noncomputable def poly [Fintype X] (G : SimpleGraph X) (z : ℝ) : ℝ :=
  ∑ a : X → Bool, if Stable G a then z ^ wtN a else 0

theorem poly_sum_equiv [Fintype X] [Fintype Y] (G : SimpleGraph X) (z : ℝ)
    (e : (X → Bool) ≃ Y) (g : Y → ℝ)
    (h : ∀ a, (if Stable G a then z ^ wtN a else 0) = g (e a)) :
    poly G z = ∑ x, g x := Fintype.sum_equiv e _ _ h

theorem split_stable (R : X → Y → Prop) (f : X ⊕ Y → Bool) :
    Stable (crossG R) f ↔
      ∀ i j, R i j → f (.inl i) = true → f (.inr j) = true → False := by
  constructor
  · exact fun h i j => h (.inl i) (.inr j)
  · intro h u v huv hu hv
    cases u with
    | inl i =>
      cases v with
      | inl k => exact False.elim huv
      | inr j => exact h i j huv hu hv
    | inr j =>
      cases v with
      | inl i => exact h i j huv hv hu
      | inr k => exact False.elim huv

noncomputable def psum [Fintype X] (Q : ((X → Bool) × (X → Bool)) → Prop)
    (z : ℝ) : ℝ := ∑ p, if Q p then z ^ size2 p else 0

def swapCoverEstimate : Prop :=
  ∀ (X : Type) [Fintype X] (G : SimpleGraph X) (z : ℝ), 0 ≤ z →
    poly (cover G) z = psum (fun p => Apart G p.1 p.2) z ∧
    psum (PairJ G) z ≤ psum (fun p => Apart G p.1 p.2) z ∧
    psum (PairJ G) z = psum (PairI G) z ∧
    psum (PairI G) z = poly G z ^ 2 ∧ poly G z ^ 2 ≤ poly (cover G) z

theorem swapCoverEstimate_proof : swapCoverEstimate := by
  intro X inst G z hz
  let e := Equiv.sumArrowEquivProdArrow X X Bool
  have he (f : X ⊕ X → Bool) : (Stable (cover G) f ↔ Apart G (e f).1 (e f).2) ∧
      wtN f = size2 (e f) :=
    ⟨split_stable G.Adj f,Fintype.sum_sum_type (fun v => (f v).toNat)⟩
  have h₁ : poly (cover G) z = psum (fun p => Apart G p.1 p.2) z := by
    unfold psum
    apply poly_sum_equiv _ _ e
    intro f
    simp only [(he f).1, (he f).2]
  have h₂ : psum (PairJ G) z ≤ psum (fun p => Apart G p.1 p.2) z := by
    apply sum_le_sum
    intro p _
    by_cases hp : PairJ G p
    · simp [hp,hp.1]
    simp only [ite_eq_right hp]
    split <;> positivity
  have h₃ : psum (PairJ G) z = psum (PairI G) z := by
    symm
    apply Fintype.sum_equiv (show ((X → Bool) × (X → Bool)) ≃ _ from
      ⟨swapPair G, swapPair G, swap_twice G, swap_twice G⟩)
    intro p
    change (if PairI G p then z ^ size2 p else 0) =
      (if PairJ G (swapPair G p) then z ^ size2 (swapPair G p) else 0)
    have iff' : PairI G p ↔ PairJ G (swapPair G p) := by
      refine ⟨swap_forward,fun h => ?_⟩
      simpa only [swap_twice G p] using swap_backward h
    simp only [iff',swap_size]
  have h₄ : psum (PairI G) z = poly G z ^ 2 := by
    rw [psum, Fintype.sum_prod_type, sq, poly, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    by_cases ha : Stable G a <;> by_cases hb : Stable G b <;>
      simp [PairI,ha,hb,size2,pow_add]
  exact ⟨h₁,h₂,h₃,h₄,by rw [h₁,← h₄,← h₃]; exact h₂⟩

noncomputable def boolSets (V : Type) [Fintype V] [DecidableEq V] : (V → Bool) ≃ Finset V where
  toFun f := univ.filter fun i => f i = true
  invFun S i := decide (i ∈ S)
  left_inv := by intro f;funext i;simp
  right_inv := by intro S;ext i;simp

variable [Fintype V]

theorem bool_mem (g : V → Bool) (i : V) : i ∈ boolSets V g ↔ g i = true := by
  simp [boolSets]

theorem bool_stable (g : V → Bool) : Stable G g ↔ stableIn G (boolSets V g) := by
  simp only [Stable,Apart,stableIn,bool_mem]
  exact ⟨fun h i hi j hj he => h i j he hi hj,fun h i j he hi hj => h i hi j hj he⟩

theorem bool_card (g : V → Bool) : (boolSets V g).card = wtN g := by
  change (univ.filter fun i => g i = true).card = _
  rw [Finset.card_filter,wtN]
  exact sum_congr rfl fun i _ => by cases g i <;> simp

theorem poly_parts (p : ℝ) : poly G p = indPoly G univ p := by
  rw [indPoly,part,Finset.powerset_univ]
  apply poly_sum_equiv G p (boolSets V)
  intro g
  rw [bool_stable,prod_const,bool_card]

def claim_36 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (indep G univ)^2 ≤ indep (cover G) univ ∧ ∀ p : ℝ, 0 < p →
    indPoly G univ p^2 ≤ indPoly (cover G) univ p ∧
    indPoly G univ p^2 ≤ indPoly (cover G) univ p^2

theorem prove_claim_36 : claim_36 := by
  intro V _ _ G
  have hh (p : ℝ) (hp : 0 < p) : indPoly G univ p^2 ≤ indPoly (cover G) univ p := by
    rw [← poly_parts,← poly_parts]
    exact (swapCoverEstimate_proof V G p hp.le).2.2.2.2
  constructor
  · have hw := hh 1 one_pos
    rw [part_one,part_one] at hw
    exact_mod_cast hw
  intro p hp
  refine ⟨hh p hp,(hh p hp).trans ?_⟩
  have h1 : 1 ≤ indPoly (cover G) univ p := by
    rw [indPoly,part]
    apply le_trans _ (Finset.single_le_sum (f := fun I => if stableIn (cover G) I then
      ∏ _i ∈ I,p else 0) (fun I _ => by split <;> positivity)
      (show (∅ : Finset (V ⊕ V)) ∈ univ.powerset by simp))
    simp [stableIn]
  nlinarith

def leftCopy (X Y : Type) [Fintype X] : Finset (X ⊕ Y) := univ.map Function.Embedding.inl
def rightCopy (X Y : Type) [Fintype Y] : Finset (X ⊕ Y) := univ.map Function.Embedding.inr

theorem inl_apply (x : X) : (Function.Embedding.inl x : X ⊕ Y) = .inl x := rfl
theorem inr_apply (y : Y) : (Function.Embedding.inr y : X ⊕ Y) = .inr y := rfl

theorem copy_union (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    leftCopy X Y ∪ rightCopy X Y = univ := by
  ext v
  cases v <;> simp [leftCopy,rightCopy]

theorem cross_bigraph [Fintype X] [Fintype Y] (E : X → Y → Prop) :
    bigraph (crossG E) (leftCopy X Y) (rightCopy X Y) := by
  refine ⟨Finset.disjoint_left.mpr ?_,?_,?_⟩
  · intro v hv hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨j,_,h⟩ := Finset.mem_map.mp hw
    cases h
  · intro i hi j hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hj
    exact id
  intro i hi j hj
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hj
  exact id

omit [DecidableEq V] in
theorem left_nb (v : V) :
    nb (cover G) (rightCopy V V) (.inl v) = (nb G univ v).map Function.Embedding.inr := by
  ext j
  simp only [nb_mem,rightCopy,Finset.mem_map,inr_apply,Finset.mem_univ,true_and]
  cases j <;> simp [cover,crossG]

omit [DecidableEq V] in
theorem right_nb (v : V) :
    nb (cover G) (leftCopy V V) (.inr v) = (nb G univ v).map Function.Embedding.inl := by
  ext j
  simp only [nb_mem,leftCopy,Finset.mem_map,inl_apply,Finset.mem_univ,true_and]
  cases j <;> simp [cover,crossG,G.adj_comm v]

omit [DecidableEq V] in
theorem cross_degs (v : V) :
    deg (cover G) (rightCopy V V) (.inl v) = deg G univ v ∧
    deg (cover G) (leftCopy V V) (.inr v) = deg G univ v := by
  simp only [deg,left_nb,right_nb,Finset.card_map,and_self]

omit [DecidableEq V] in
theorem bound_cover (p : ℝ) :
    bound (cover G) (leftCopy V V) (rightCopy V V) p p = bound G univ univ p p := by
  rw [bound,blockG,bound,blockG]
  refine congrArg₂ (· * ·) ?_ ?_
  · unfold isos
    rw [leftCopy,Finset.prod_map]
    exact prod_congr rfl fun i _ => congrArg (bonus p) (cross_degs G i).1
  conv_lhs => arg 1; rw [rightCopy]
  rw [Finset.prod_map]
  refine prod_congr rfl fun j _ => ?_
  change rowG (cover G) _ _ _ _ _ (.inr j) = _
  rw [rowG,rowG,(cross_degs G j).2,right_nb,Finset.prod_map]
  refine congrArg₂ (· * ·) rfl ?_
  exact prod_congr rfl fun i _ =>
    congrArg (fun n : ℕ => edgeVal p p (deg G univ j) n) (cross_degs G i).1

omit [DecidableEq V] in
theorem three_of_cover (h : threeStep (cover G) univ) : threeStep G univ := by
  intro a _ b _ c _ d _ h1 h2 h3
  exact h (.inl a) (mem_univ _) (.inr b) (mem_univ _) (.inl c) (mem_univ _) (.inr d) (mem_univ _)
    h1 h2.symm h3

noncomputable def earlier (i j : V) : Prop := Fintype.equivFin V i < Fintype.equivFin V j

omit [DecidableEq V] in
theorem earlier_rev (h : G.Adj i j) : ¬ earlier i j ↔ earlier j i := by
  have hne := (Fintype.equivFin V).injective.ne h.ne
  exact not_lt.trans (le_iff_lt_or_eq.trans (or_iff_left hne.symm))

noncomputable def onEdges (S : Finset V) (z : V → V → ℝ) :=
  ∏ i ∈ S, ∏ j ∈ (nb G S i).filter (earlier i), z i j

omit [DecidableEq V] in
theorem onEdges_sq (S : Finset V) (z : V → V → ℝ)
    (hs : ∀ i j, z i j = z j i) :
    (onEdges G S z)^2 = ∏ i ∈ S, ∏ j ∈ nb G S i, z i j := by
  have ht : (∏ i ∈ S, ∏ j ∈ (nb G S i).filter (fun j => ¬ earlier i j), z i j) =
      onEdges G S z := by
    simp only [onEdges,Finset.prod_filter]
    rw [swap_nb G S S (fun j i => if ¬ earlier i j then z i j else 1)]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
    simp only [earlier_rev G ((nb_mem G).mp hj).2.symm,hs j i]
  rw [sq]
  conv_lhs => arg 2; rw [← ht]
  rw [onEdges,← Finset.prod_mul_distrib]
  exact prod_congr rfl fun i _ => Finset.prod_filter_mul_prod_filter_not _ (earlier i) (z i)

noncomputable def pairVal (S : Finset V) (p : ℝ) (i j : V) :=
  edgeVal p p (deg G S j) (deg G S i)

noncomputable def ub (S : Finset V) (p : ℝ) :=
  isos G S S p * onEdges G S (pairVal G S p)

omit [DecidableEq V] in
theorem ub_pos (S : Finset V) (hp : 0 ≤ p) : 0 < ub G S p :=
  mul_pos (prod_pos fun _ _ => bonus_pos hp _) (prod_pos fun _ _ =>
    prod_pos fun _ _ => edgeVal_pos hp hp (by positivity) (by positivity))

omit [DecidableEq V] in
theorem ub_sq (S : Finset V) (p : ℝ) :
    ub G S p ^ 2 = bound G S S p p := by
  rw [ub,mul_pow,onEdges_sq G S (pairVal G S p) (fun i j => edge_symm _ _ _ _),bound,blockG]
  unfold rowG pairVal isos
  rw [prod_mul_distrib,← mul_assoc,sq]
  refine congrArg₂ (· * ·) rfl ?_
  exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => edge_symm _ _ _ _

omit [Fintype V] in
theorem self_row_side (h : bigraph G L R) (p : ℝ) (hi : i ∈ L) :
    rowG G (L ∪ R) (L ∪ R) p p (L ∪ R) i = rowG G R L p p R i := by
  rw [rowG,rowG,nb_left G h hi,show deg G (L ∪ R) i = deg G R i from
    congrArg Finset.card (nb_left G h hi)]
  refine congrArg₂ (· * ·) rfl ?_
  exact prod_congr rfl fun j hj => by
    rw [show deg G (L ∪ R) j = deg G L j from congrArg Finset.card (nb_right G h (nb_sub G _ _ hj))]

omit [Fintype V] in
theorem self_block (h : bigraph G L R) (p : ℝ) :
    bound G (L ∪ R) (L ∪ R) p p = bound G L R p p ^ 2 := by
  have ha : isos G (L ∪ R) (L ∪ R) p = isos G L R p * isos G R L p := by
    unfold isos
    rw [Finset.prod_union h.1]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => congrArg (bonus p)
      (congrArg Finset.card (nb_left G h hi))) (prod_congr rfl fun j hj => congrArg (bonus p)
      (congrArg Finset.card (nb_right G h hj)))
  have hb : (∏ i ∈ L, rowG G (L ∪ R) (L ∪ R) p p (L ∪ R) i) =
      ∏ i ∈ L, rowG G R L p p R i := prod_congr rfl fun _ hi => self_row_side G h p hi
  have hc : (∏ i ∈ R, rowG G (L ∪ R) (L ∪ R) p p (L ∪ R) i) =
      ∏ i ∈ R, rowG G L R p p L i := by
    rw [Finset.union_comm]
    exact prod_congr rfl fun _ hi => self_row_side G (bi_swap G h) p hi
  rw [sq]
  conv_rhs => arg 1;rw [bound_swap]
  unfold bound blockG
  rw [ha,Finset.prod_union h.1,hb,hc]
  ring

theorem ub_side (hp : 0 < p) (h : bigraph G L R) : ub G (L ∪ R) p = bound G L R p p := by
  have he := (ub_sq G (L ∪ R) p).trans (self_block G h p)
  have ht : 0 < bound G L R p p := blockG_pos G _ _ hp hp _ _
  nlinarith [ub_pos G (L ∪ R) hp.le]

omit [DecidableEq V] [Fintype V] in
theorem neighbor_pair {S : Finset V} (h : threeStep G S)
    (hi : i ∈ S) (hj : j ∈ S) (hij : G.Adj i j) :
    ∀ v ∈ nb G S i, nb G S v = nb G S j := by
  intro v hv
  obtain ⟨hv',hiv⟩ := (nb_mem G).mp hv
  exact three_nb G h hv' hi hj hiv.symm hij

noncomputable def pickN (S : Finset V) (i : V) : V :=
  if h : (nb G S i).Nonempty then h.choose else i

omit [DecidableEq V] [Fintype V] in
theorem pickN_mem {S : Finset V} (hj : j ∈ S) (hij : G.Adj i j) :
    pickN G S i ∈ nb G S i := by
  have h : (nb G S i).Nonempty := ⟨j,(nb_mem G).mpr ⟨hj,hij⟩⟩
  rw [pickN,dite_eq_left h]
  exact h.choose_spec

omit [DecidableEq V] [Fintype V] in
theorem pickN_two {S : Finset V} (h : threeStep G S)
    (hi : i ∈ S) (hj : j ∈ S) (hij : G.Adj i j) : pickN G S (pickN G S i) = pickN G S j := by
  have he := neighbor_pair G h hi hj hij _ (pickN_mem G hj hij)
  have hn : (nb G S j).Nonempty := ⟨i,(nb_mem G).mpr ⟨hi,hij.symm⟩⟩
  have h' : (nb G S (pickN G S i)).Nonempty := he.symm ▸ hn
  have h1 (u : V) (hu : (nb G S u).Nonempty) : pickN G S u = hu.choose := by
    rw [pickN,dite_eq_left hu]
  rw [h1 _ h',h1 j hn]
  let g : {s : Finset V // s.Nonempty} → V := fun s => s.property.choose
  exact congrArg g (show (⟨nb G S (pickN G S i),h'⟩ : {s : Finset V // s.Nonempty}) =
    ⟨nb G S j,hn⟩ from Subtype.ext he)

noncomputable def firstColor (S : Finset V) (i : V) :=
  earlier (pickN G S i) (pickN G S (pickN G S i))

omit [DecidableEq V] in
theorem step_color {S : Finset V} (h : threeStep G S) (hi : i ∈ S) (hj : j ∈ S)
    (he : G.Adj i j) : firstColor G S i ↔ ¬ firstColor G S j := by
  have h1 := pickN_mem G hj he
  have h2 := pickN_mem G hi he.symm
  rw [← neighbor_pair G h hi hj he _ h1] at h2
  rw [firstColor,firstColor,pickN_two G h hi hj he,pickN_two G h hj hi he.symm,
    earlier_rev G ((nb_mem G).mp h2).2.symm]

theorem three_bigraph {S : Finset V} (h : threeStep G S) :
    ∃ L R, L ∪ R = S ∧ bigraph G L R := by
  refine ⟨S.filter (firstColor G S),S.filter (fun i => ¬ firstColor G S i),?_,?_,?_,?_⟩
  · ext i;simp only [Finset.mem_union,Finset.mem_filter];tauto
  · exact Finset.disjoint_left.mpr fun _ hi hi' => (Finset.mem_filter.mp hi').2 (Finset.mem_filter.mp hi).2
  · intro i hi j hj he
    obtain ⟨hi',h1⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj',h2⟩ := Finset.mem_filter.mp hj
    exact (step_color G h hi' hj' he).mp h1 h2
  intro i hi j hj he
  obtain ⟨hi',h1⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj',h2⟩ := Finset.mem_filter.mp hj
  exact h1 ((step_color G h hi' hj' he).mpr h2)

theorem bipartite_bound {S : Finset V} (he : L ∪ R = S) (h : bigraph G L R) (hp : 0 < p) :
    indPoly G S p ≤ ub G S p ∧ (indPoly G S p = ub G S p ↔ threeStep G S) := by
  subst S
  rw [ub_side G hp h]
  exact bi_all G _ L R (fun _ => p) p p rfl h ⟨fun _ _ => rfl,fun _ _ => rfl⟩ hp hp

theorem cover_formula (hp : 0 < p) : ub (cover G) univ p = ub G univ p ^ 2 := by
  have h := ub_side (cover G) hp (cross_bigraph G.Adj)
  rw [copy_union] at h
  rw [h,bound_cover,ub_sq]

theorem ub_global (hp : 0 < p) :
    indPoly G univ p ≤ ub G univ p ∧
    (indPoly G univ p = ub G univ p ↔ threeStep G univ) := by
  obtain ⟨h1,h2⟩ := bipartite_bound (cover G) (copy_union V V) (cross_bigraph G.Adj) hp
  have h3 := ((prove_claim_36 V G).2 p hp).1
  have h4 := cover_formula G hp
  have hm := (h3.trans h1).trans_eq h4
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hm,ub_pos G univ hp.le]
  · intro he
    apply three_of_cover G
    exact h2.mp (le_antisymm h1 (h4.trans_le (by rwa [← he])))
  intro he
  obtain ⟨L,R,hLR,h⟩ := three_bigraph G he
  exact (bipartite_bound G hLR h hp).2.mpr he

def claim_37 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    bigraph (cover G) (leftCopy V V) (rightCopy V V) ∧
    (∀ v, deg (cover G) univ (.inl v) = deg G univ v ∧
      deg (cover G) univ (.inr v) = deg G univ v) ∧
    ub G univ 1^2 = ub (cover G) univ 1 ∧
    (indep G univ:ℝ) ≤ ub G univ 1 ∧
    ∀ p : ℝ, 0 < p → ub G univ p^2 = ub (cover G) univ p ∧
      indPoly G univ p ≤ ub G univ p ∧ (indPoly G univ p = ub G univ p ↔ threeStep G univ)

theorem prove_claim_37 : claim_37 := by
  intro V _ _ G
  have hm := (ub_global G one_pos).1
  rw [part_one] at hm
  refine ⟨cross_bigraph G.Adj,?_,(cover_formula G one_pos).symm,hm,fun p hp =>
    ⟨(cover_formula G hp).symm,ub_global G hp⟩⟩
  intro v
  have h := cross_bigraph G.Adj
  have hx := nb_left (cover G) h (show Sum.inl v ∈ leftCopy V V by simp [leftCopy])
  have hy := nb_right (cover G) h (show Sum.inr v ∈ rightCopy V V by simp [rightCopy])
  rw [copy_union] at hx hy
  exact ⟨(congrArg Finset.card hx).trans (cross_degs G v).1,
    (congrArg Finset.card hy).trans (cross_degs G v).2⟩

omit [Fintype V] in
theorem complete_part (h : bigraph G L R) (he : ∀ i ∈ L, ∀ j ∈ R, G.Adj i j)
    (z : V → ℝ) : part G (L ∪ R) z = (∏ i ∈ L, (1+z i))+(∏ i ∈ R, (1+z i))-1 := by
  have hf : (L ∪ R).powerset.filter (stableIn G) = L.powerset ∪ R.powerset := by
    ext I
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_union]
    constructor
    · rintro ⟨hi,hs⟩
      by_cases hL : I ⊆ L
      · exact Or.inl hL
      obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hL
      have hR := (Finset.mem_union.mp (hi hj)).resolve_left hj'
      exact Or.inr fun i hui => (Finset.mem_union.mp (hi hui)).resolve_left
        fun hh => hs i hui j hj (he i hh j hR)
    rintro (h'|h')
    · exact ⟨Finset.Subset.trans h' Finset.subset_union_left,stable_sub G h' h.2.1⟩
    exact ⟨Finset.Subset.trans h' Finset.subset_union_right,stable_sub G h' h.2.2⟩
  have hi : L.powerset ∩ R.powerset = {∅} := by
    ext I
    simp only [Finset.mem_inter,Finset.mem_powerset,Finset.mem_singleton]
    constructor
    · rintro ⟨h1,h2⟩
      exact Finset.eq_empty_iff_forall_notMem.mpr fun _ h' =>
        Finset.disjoint_left.mp h.1 (h1 h') (h2 h')
    rintro rfl; simp
  rw [part,← Finset.sum_filter,hf,Finset.prod_one_add,Finset.prod_one_add,eq_sub_iff_add_eq]
  have e := Finset.sum_union_inter (s₁ := L.powerset) (s₂ := R.powerset)
    (f := fun I => ∏ i ∈ I, z i)
  simpa only [hi,Finset.sum_singleton,Finset.prod_empty] using e

def completeK (a b : ℕ) := crossG (fun (_ : Fin a) (_ : Fin b) => True)

theorem complete_eq (a b : ℕ) (p : ℝ) :
    indPoly (completeK a b) univ p = (1+p)^a+(1+p)^b-1 := by
  have h := cross_bigraph (fun (_ : Fin a) (_ : Fin b) => True)
  have he : ∀ i ∈ leftCopy (Fin a) (Fin b), ∀ j ∈ rightCopy (Fin a) (Fin b),
      (completeK a b).Adj i j := by
    intro i hi j hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hj
    exact True.intro
  have hh := complete_part (completeK a b) h he (fun _ => p)
  rw [copy_union,prod_const,prod_const] at hh
  simpa only [indPoly,leftCopy,rightCopy,Finset.card_map,Finset.card_univ,Fintype.card_fin] using hh

def claim_38 : Prop :=
  ∀ a b : ℕ, (indep (completeK a b) univ:ℝ) = (2:ℝ)^a+2^b-1 ∧
    ∀ p : ℝ, indPoly (completeK a b) univ p = (1+p)^a+(1+p)^b-1

theorem prove_claim_38 : claim_38 := by
  intro a b
  have h := complete_eq a b 1
  rw [part_one,show (1:ℝ)+1=2 by norm_num] at h
  exact ⟨h,complete_eq _ _⟩

noncomputable def upperPoly (S : Finset V) (p : ℝ) :=
  onEdges G S (fun i j => indPoly (completeK (deg G S j) (deg G S i)) univ p^
    (1/((deg G S i:ℝ)*deg G S j)))

noncomputable def upperCount (S : Finset V) :=
  onEdges G S (fun i j => (indep (completeK (deg G S i) (deg G S j)) univ:ℝ)^
    (1/((deg G S i:ℝ)*deg G S j)))

noncomputable def upperFormula (S : Finset V) (p : ℝ) :=
  onEdges G S (fun i j => ((1+p)^deg G S i+(1+p)^deg G S j-1)^
    (1/((deg G S i:ℝ)*deg G S j)))

omit [DecidableEq V] in
theorem upperFormula_eq (S : Finset V) (p : ℝ) : upperFormula G S p = onEdges G S (pairVal G S p) := by
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [pairVal,edgeVal,mix,Real.rpow_natCast,Real.rpow_natCast]

omit [DecidableEq V] in
theorem upperPoly_eq (S : Finset V) (p : ℝ) : upperPoly G S p = upperFormula G S p := by
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  dsimp only
  rw [complete_eq,add_comm ((1+p)^deg G S j)]

omit [DecidableEq V] in
theorem upperCount_eq (S : Finset V) : upperCount G S = upperFormula G S 1 := by
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  dsimp only
  rw [(prove_claim_38 _ _).1,show (1:ℝ)+1=2 by norm_num]

omit [DecidableEq V] in
theorem upper_noIso {S : Finset V} (hs : noIso G S) (p : ℝ) : ub G S p = upperFormula G S p := by
  have h : isos G S S p = 1 := prod_eq_one fun i hi => by rw [bonus,ite_eq_right (hs i hi).ne']
  rw [ub,h,one_mul,upperFormula_eq]

def claim_39 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : ℝ), noIso G univ → 0 < p →
    indPoly G univ p ≤ upperPoly G univ p ∧ upperPoly G univ p = upperFormula G univ p ∧
    (indPoly G univ p = upperPoly G univ p ↔ bicliqueDecomp G univ (fun _ _ => True))

theorem prove_claim_39 : claim_39 := by
  intro V _ _ G p hs hp
  have h := ub_global G hp
  rw [upperPoly_eq,← upper_noIso G hs,bi_decomp_iff G hs _ (fun _ _ _ => trivial)]
  exact ⟨h.1,rfl,h.2⟩

def claim_40 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), noIso G univ →
    (indep G univ:ℝ) ≤ upperCount G univ ∧
    upperCount G univ = onEdges G univ (fun i j =>
      ((2:ℝ)^deg G univ i+2^deg G univ j-1)^(1/((deg G univ i:ℝ)*deg G univ j))) ∧
    ((indep G univ:ℝ) = upperCount G univ ↔ bicliqueDecomp G univ (fun _ _ => True))

theorem prove_claim_40 : claim_40 := by
  intro V _ _ G hs
  have h := prove_claim_39 V G 1 hs one_pos
  rw [part_one,upperPoly_eq] at h
  rw [upperCount_eq]
  exact ⟨h.1,by rw [upperFormula,show (1:ℝ)+1=2 by norm_num],h.2.2⟩

omit [DecidableEq V] [Fintype V] in
theorem reg_noIso {S : Finset V} {d : ℕ} (h : regularOn G S d) (hd : 0 < d) : noIso G S := by
  intro i hi
  rwa [h i hi]

omit [DecidableEq V] [Fintype V] in
theorem reg_sides {S : Finset V} {d : ℕ} (h : regularOn G S d) (A B : Finset V)
    (hs : sides G S A B) : A.card = d ∧ B.card = d := by
  obtain ⟨a,ha⟩ := hs.1
  obtain ⟨b,hb⟩ := hs.2.1
  have hb' : b ∈ S := nb_sub G S a (by rwa [hs.2.2.2.1 a ha])
  have ha' : a ∈ S := nb_sub G S b (by rwa [hs.2.2.2.2 b hb])
  exact ⟨(congrArg Finset.card (hs.2.2.2.2 b hb).symm).trans (h b hb'),
    (congrArg Finset.card (hs.2.2.2.1 a ha).symm).trans (h a ha')⟩

omit [DecidableEq V] in
theorem reg_ub {S : Finset V} {d : ℕ} (h : regularOn G S d) (hd : 0 < d) (hp : 0 < p) :
    ub G S p = (2*(1+p)^d-1)^((S.card:ℝ)/(2*d)) := by
  let base := 2*(1+p)^d-1
  have hb : 0 < base := by
    unfold base
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 1+p by linarith) (n := d)]
  have h0 : isos G S S p = 1 := prod_eq_one fun i hi => by
    rw [bonus,h i hi,ite_eq_right hd.ne']
  have h1 (i) (hi : i ∈ S) :
      rowG G S S p p S i = base^(1/(d:ℝ)) := by
    have he (j) (hj : j ∈ nb G S i) : edgeVal p p (deg G S i) (deg G S j) =
        base^(1/((d:ℝ)*d)) := by
      unfold base
      rw [h i hi,h j (nb_sub G S i hj),edgeVal,mix,Real.rpow_natCast,two_mul]
    rw [rowG,bonus,ite_eq_right (reg_noIso G h hd i hi).ne',prod_congr rfl he,one_mul,prod_const,
      show (nb G S i).card = d from h i hi,rpow_prod_count hb,show 1/((d:ℝ)*d)*d = 1/d by field_simp]
  have h2 : ub G S p^2 = (base^((S.card:ℝ)/(2*d)))^2 := by
    rw [ub_sq,bound,blockG,h0,one_mul,prod_congr rfl h1,prod_const,rpow_prod_count hb,
      rpow_prod_count hb]
    congr 1
    norm_num
    ring
  change _ = base^_
  nlinarith only [h2,ub_pos G S hp.le,Real.rpow_pos_of_pos hb ((S.card:ℝ)/(2*d))]

def weightedRegularSharp : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (p : ℝ),
    0 < d → regularOn G univ d → 0 < p →
    let a := (Fintype.card V:ℝ)/(2*d)
    let F := indPoly (completeK d d) univ p^a
    indPoly G univ p ≤ F ∧ F = (2*(1+p)^d-1)^a ∧
    (indPoly G univ p = F ↔ bicliqueDecomp G univ (fun A B => A.card = d ∧ B.card = d))

theorem weightedRegularSharp_holds : weightedRegularSharp := by
  intro V _ _ G d p hd h hp
  have hu := ub_global G hp
  rw [reg_ub G h hd hp,Finset.card_univ] at hu
  dsimp only
  rw [complete_eq,← two_mul,bi_decomp_iff G (reg_noIso G h hd) _ (reg_sides G h)]
  exact ⟨hu.1,rfl,hu.2⟩

def claim_41 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (p : ℝ),
    0 < d → regularOn G univ d → 0 < p →
    let a := (Fintype.card V:ℝ)/(2*d)
    let F := indPoly (completeK d d) univ p^a
    indPoly G univ p ≤ F ∧ F = (2*(1+p)^d-1)^a

theorem prove_claim_41 : claim_41 := by
  intro V _ _ G d p hd h hp
  have ht := weightedRegularSharp_holds V G d p hd h hp
  exact ⟨ht.1,ht.2.1⟩

def claim_42 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ),
    0 < d → regularOn G univ d →
    let a := (Fintype.card V:ℝ)/(2*d)
    let F := (indep (completeK d d) univ:ℝ)^a
    (indep G univ:ℝ) ≤ F ∧ F = ((2:ℝ)^(d+1)-1)^a ∧
    ((indep G univ:ℝ) = F ↔ bicliqueDecomp G univ (fun A B => A.card = d ∧ B.card = d))

theorem prove_claim_42 : claim_42 := by
  intro V _ _ G d hd h
  have ht := weightedRegularSharp_holds V G d 1 hd h one_pos
  dsimp only at ht ⊢
  rw [part_one,part_one,show (1:ℝ)+1=2 by norm_num,mul_comm 2 ((2:ℝ)^d),← pow_succ] at ht
  exact ht

def claim_43 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ),
    0 < d → regularOn G univ d → 0 < Fintype.card V →
    (indep G univ:ℝ)^(1/(Fintype.card V:ℝ)) ≤ (indep (completeK d d) univ:ℝ)^(1/(2*(d:ℝ))) ∧
    ((indep G univ:ℝ)^(1/(Fintype.card V:ℝ)) = (indep (completeK d d) univ:ℝ)^(1/(2*(d:ℝ))) ↔
      bicliqueDecomp G univ (fun A B => A.card = d ∧ B.card = d))

theorem prove_claim_43 : claim_43 := by
  intro V _ _ G d hd h hn
  obtain ⟨h1,_,h2⟩ := prove_claim_42 V G d hd h
  have h3 : ((indep (completeK d d) univ:ℝ)^((Fintype.card V:ℝ)/(2*d)))^(1/(Fintype.card V:ℝ)) =
      (indep (completeK d d) univ:ℝ)^(1/(2*(d:ℝ))) := by
    rw [← Real.rpow_mul (by positivity),show (Fintype.card V:ℝ)/(2*d)*(1/(Fintype.card V:ℝ)) = 1/(2*d) by field_simp]
  rw [← h3]
  refine ⟨Real.rpow_le_rpow (by positivity) h1 (by positivity),?_,?_⟩
  · intro he
    exact h2.mp (h1.eq_or_lt.resolve_right fun hs =>
      (Real.rpow_lt_rpow (by positivity) hs (by positivity : 0 < 1/(Fintype.card V:ℝ))).ne he)
  intro he
  rw [h2.mpr he]

noncomputable def isoNum (S : Finset V) := (S.filter fun i => deg G S i = 0).card

noncomputable def jCount (S : Finset V) := (2:ℝ)^isoNum G S * upperCount G S

omit [DecidableEq V] [Fintype V] in
theorem isos_exp (S : Finset V) (p : ℝ) : isos G S S p = (1+p)^isoNum G S := by
  rw [isos,isoNum,← Finset.prod_const,Finset.prod_filter]
  rfl

omit [DecidableEq V] in
theorem ub_one (S : Finset V) : ub G S 1 = jCount G S := by
  rw [jCount,ub,isos_exp,upperCount_eq,upperFormula_eq,show (1:ℝ)+1=2 by norm_num]

def claim_44 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (indep G univ:ℝ) ≤ jCount G univ ∧
    jCount G univ ^ 2 = jCount (cover G) univ ∧
    ∀ p : ℝ, 0 < p → indPoly G univ p ≤ (1+p)^isoNum G univ * upperFormula G univ p

theorem prove_claim_44 : claim_44 := by
  intro V _ _ G
  have h := prove_claim_37 V G
  rw [ub_one,ub_one] at h
  refine ⟨h.2.2.2.1,h.2.2.1,fun p hp => ?_⟩
  rw [upperFormula_eq,← isos_exp]
  exact (ub_global G hp).1

theorem ub_recur_left {S : Finset V} (he : L ∪ R = S) (h : bigraph G L R)
    (hl : l ∈ L) (hm : maximumAt G S l) (hd : 0 < deg G S l) (hp : 0 < p) :
    ub G (S.erase l) p+p*ub G (restV G S l) p ≤ ub G S p := by
  subst S
  have h1 := bi_sub G h (Finset.erase_subset l L) (Finset.Subset.refl R)
  have h2 := bi_sub G h (Finset.erase_subset l L) (show outsideR G R l ⊆ R from Finset.sdiff_subset)
  rw [bi_erase G h hl,bi_rest G h hl,ub_side G hp h,ub_side G hp h1,ub_side G hp h2]
  exact (prove_claim_33 V G L R l p p hp hp (top_left G h hl hm hd)).1

theorem ub_recur {S : Finset V} (he : L ∪ R = S) (h : bigraph G L R)
    (hm : maximumAt G S l) (hp : 0 < p) :
    ub G (S.erase l) p+p*ub G (restV G S l) p ≤ ub G S p := by
  by_cases hd : 0 < deg G S l
  · have hh := hm.1
    rw [← he] at hh
    rcases Finset.mem_union.mp hh with hh|hh
    · exact ub_recur_left G he h hh hm hd hp
    exact ub_recur_left G ((Finset.union_comm _ _).trans he) (bi_swap G h) hh hm hd hp
  have hs : stableIn G S := fun i hi j hj hij => hd ((deg_pos G hj hij).trans_le (hm.2 i hi))
  have ha (T : Finset V) (hT : T ⊆ S) : indPoly G T p = ub G T p := by
    have ht := stable_sub G hT hs
    have hb : bigraph G T ∅ := ⟨by simp,ht,by simp [stableIn]⟩
    exact (bipartite_bound G (Finset.union_empty _) hb hp).2.mpr
      (fun a a' b b' _ _ _ _ ab => False.elim (ht a a' b b' ab))
  rw [← ha _ (Finset.erase_subset _ _),← ha (restV G S l) Finset.sdiff_subset,
    ← ha _ (Finset.Subset.refl S),(prove_claim_9 V G S l hm.1).2 p]

def claim_45 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (w : V), (∃ L R, L ∪ R = S ∧ bigraph G L R) → maximumAt G S w →
    jCount G (S.erase w)+jCount G (restV G S w) ≤ jCount G S

theorem prove_claim_45 : claim_45 := by
  rintro V _ _ G S w ⟨L,R,he,h⟩ hm
  simpa only [ub_one,one_mul] using ub_recur G he h hm one_pos

def separated (L R : Finset V) : Prop :=
  Disjoint L R ∧ ∀ i ∈ L, ∀ j ∈ R, ¬ G.Adj i j

omit [DecidableEq V] [Fintype V] in
theorem sep_swap (h : separated G L R) : separated G R L :=
  ⟨h.1.symm,fun i hi j hj h' => h.2 j hj i hi h'.symm⟩

omit [Fintype V] in
theorem sep_nb (h : separated G L R) (hi : i ∈ L) :
    nb G (L ∪ R) i = nb G L i := by
  ext j
  simp only [nb_mem,Finset.mem_union]
  exact ⟨fun he => ⟨he.1.resolve_right fun hj => h.2 i hi j hj he.2,he.2⟩,
    fun h' => ⟨Or.inl h'.1,h'.2⟩⟩

omit [Fintype V] in
theorem sep_stable (h : separated G L R) (hu : U ⊆ L) (ht : T ⊆ R) :
    stableIn G (U ∪ T) ↔ stableIn G U ∧ stableIn G T := by
  refine ⟨fun hs => ⟨stable_sub G Finset.subset_union_left hs,stable_sub G Finset.subset_union_right hs⟩,?_⟩
  rintro ⟨h1,h2⟩ i hi j hj
  rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
  · exact h1 i hi j hj
  · exact h.2 i (hu hi) j (ht hj)
  · exact (sep_swap G h).2 i (ht hi) j (hu hj)
  exact h2 i hi j hj

omit [Fintype V] in
theorem sep_part (h : separated G L R) (z : V → ℝ) :
    part G (L ∪ R) z = part G L z * part G R z := by
  unfold part
  rw [Finset.sum_mul_sum,← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun a _ => a.1 ∪ a.2) (fun I _ => (I ∩ L,I ∩ R)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp ha
    exact Finset.mem_powerset.mpr (Finset.union_subset_union
      (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2))
  · exact fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · rintro ⟨A,B⟩ ha
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp ha
    have hA : A ⊆ L := Finset.mem_powerset.mp h1
    have hB : B ⊆ R := Finset.mem_powerset.mp h2
    apply Prod.ext
    · ext i
      simp only [Finset.mem_inter,Finset.mem_union]
      exact ⟨fun h' => h'.1.resolve_right (fun hi => Finset.disjoint_left.mp h.1 h'.2 (hB hi)),
        fun hi => ⟨Or.inl hi,hA hi⟩⟩
    ext i
    simp only [Finset.mem_inter,Finset.mem_union]
    exact ⟨fun h' => h'.1.resolve_left (fun hi => Finset.disjoint_left.mp h.1 (hA hi) h'.2),
      fun hi => ⟨Or.inr hi,hB hi⟩⟩
  · intro I hI
    ext i
    simp only [Finset.mem_inter,Finset.mem_union]
    exact ⟨fun hi => hi.elim And.left And.left,fun hi =>
      (Finset.mem_union.mp (Finset.mem_powerset.mp hI hi)).imp (And.intro hi) (And.intro hi)⟩
  rintro ⟨A,B⟩ ha
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp ha
  have hA : A ⊆ L := Finset.mem_powerset.mp h1
  have hB : B ⊆ R := Finset.mem_powerset.mp h2
  by_cases hx : stableIn G A <;> by_cases hy : stableIn G B <;>
    simp [sep_stable G h hA hB,hx,hy,Finset.prod_union (Disjoint.mono hA hB h.1)]

noncomputable def weightedUB (S : Finset V) (z : V → ℝ) :=
  (∏ i ∈ S, bonus (z i) (deg G S i)) *
    onEdges G S (fun i j => edgeVal (z i) (z j) (deg G S j) (deg G S i))

theorem sep_weighted (h : separated G L R) (z : V → ℝ) :
    weightedUB G (L ∪ R) z = weightedUB G L z * weightedUB G R z := by
  let g (S : Finset V) (i : V) := bonus (z i) (deg G S i) *
    ∏ j ∈ (nb G S i).filter (earlier i), edgeVal (z i) (z j) (deg G S j) (deg G S i)
  have he (S) : weightedUB G S z = ∏ i ∈ S, g S i := by
    unfold g;rw [prod_mul_distrib];rfl
  have hw {U T : Finset V} (hs : separated G U T) (i) (hi : i ∈ U) :
      g (U ∪ T) i = g U i := by
    unfold g
    rw [sep_nb G hs hi,show deg G (U ∪ T) i = deg G U i from
      congrArg Finset.card (sep_nb G hs hi)]
    refine congrArg₂ (· * ·) rfl (prod_congr rfl fun j hj => ?_)
    rw [show deg G (U ∪ T) j = deg G U j from
      congrArg Finset.card (sep_nb G hs (nb_sub G _ _ (Finset.mem_filter.mp hj).1))]
  rw [he,he,he,Finset.prod_union h.1]
  refine congrArg₂ (· * ·) (prod_congr rfl (hw h)) ?_
  rw [Finset.union_comm]
  exact prod_congr rfl (hw (sep_swap G h))

theorem weighted_bi {z : V → ℝ} (h : bigraph G L R) (hz : twoWeights L R z p q)
    (hp : 0 < p) (hq : 0 < q) : weightedUB G (L ∪ R) z = bound G L R p q := by
  have hi : (∏ i ∈ L ∪ R, bonus (z i) (deg G (L ∪ R) i)) = isos G L R p * isos G R L q := by
    rw [Finset.prod_union h.1]
    exact congrArg₂ (· * ·)
      (prod_congr rfl fun i h' => congrArg₂ bonus (hz.1 i h') (congrArg Finset.card (nb_left G h h')))
      (prod_congr rfl fun i h' => congrArg₂ bonus (hz.2 i h') (congrArg Finset.card (nb_right G h h')))
  let f := fun i j => edgeVal (z i) (z j) (deg G (L ∪ R) j) (deg G (L ∪ R) i)
  let e := fun i j => edgeVal p q (deg G L j) (deg G R i)
  have hf (i j) : f i j = f j i := edge_symm _ _ _ _
  have ht (i) (hi : i ∈ L) (j) (hj : j ∈ R) : f i j = e i j := by
    unfold f e
    rw [hz.1 i hi,hz.2 j hj,show deg G (L ∪ R) j = deg G L j from congrArg Finset.card (nb_right G h hj),
      show deg G (L ∪ R) i = deg G R i from congrArg Finset.card (nb_left G h hi)]
  have hL : (∏ i ∈ L, ∏ j ∈ nb G (L ∪ R) i, f i j) = ∏ j ∈ R, ∏ i ∈ nb G L j, e i j := by
    rw [swap_nb G L R e]
    refine prod_congr rfl fun i hi => ?_
    rw [nb_left G h hi]
    exact prod_congr rfl fun j hj => ht i hi j (nb_sub G _ _ hj)
  have hR : (∏ j ∈ R, ∏ i ∈ nb G (L ∪ R) j, f j i) = ∏ j ∈ R, ∏ i ∈ nb G L j, e i j := by
    refine prod_congr rfl fun j hj => ?_
    rw [nb_right G h hj]
    exact prod_congr rfl fun i hi => (hf j i).trans (ht i (nb_sub G _ _ hi) j hj)
  have he : onEdges G (L ∪ R) f = ∏ j ∈ R, ∏ i ∈ nb G L j, e i j := by
    have h2 := onEdges_sq G (L ∪ R) f hf
    rw [Finset.prod_union h.1,hL,hR,← sq] at h2
    have h3 (i) (hi : i ∈ L ∪ R) : 0 < z i := by
      rcases Finset.mem_union.mp hi with hi|hi
      · rwa [hz.1 i hi]
      rwa [hz.2 i hi]
    have h4 : 0 < onEdges G (L ∪ R) f := prod_pos fun i hi => prod_pos fun j hj =>
      edgeVal_pos (h3 i hi).le (h3 j (nb_sub G _ _ (Finset.mem_filter.mp hj).1)).le
        (by positivity) (by positivity)
    have h5 : 0 < ∏ j ∈ R, ∏ i ∈ nb G L j, e i j := prod_pos fun _ _ => prod_pos fun _ _ =>
      edgeVal_pos hp.le hq.le (by positivity) (by positivity)
    exact (sq_eq_sq₀ h4.le h5.le).mp h2
  change (∏ i ∈ L ∪ R, bonus (z i) (deg G (L ∪ R) i)) * onEdges G (L ∪ R) f = _
  rw [hi,he,bound,blockG]
  unfold rowG
  rw [prod_mul_distrib,mul_assoc]
  rfl

def claim_46 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L R : Finset V),
    separated G L R → indep G (L ∪ R) = indep G L*indep G R ∧
    jCount G (L ∪ R) = jCount G L*jCount G R ∧
    (∀ z : V → ℝ, part G (L ∪ R) z = part G L z*part G R z ∧
      weightedUB G (L ∪ R) z = weightedUB G L z*weightedUB G R z) ∧
    ∀ p : ℝ, low G (L ∪ R) p = low G L p * low G R p

theorem prove_claim_46 : claim_46 := by
  intro V _ _ G L R h
  refine ⟨?_,?_,fun z => ⟨sep_part G h z,sep_weighted G h z⟩,?_⟩
  · have e : indPoly G (L ∪ R) 1 = indPoly G L 1 * indPoly G R 1 := sep_part G h _
    rw [part_one,part_one,part_one] at e
    exact_mod_cast e
  · rw [← ub_one,← ub_one,← ub_one]
    exact sep_weighted G h (fun _ => 1)
  intro p
  unfold low deg
  rw [Finset.prod_union h.1]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => by rw [sep_nb G h hi]) ?_
  rw [Finset.union_comm]
  exact prod_congr rfl fun j hj => by rw [sep_nb G (sep_swap G h) hj]

noncomputable def expandA (p q D s u : ℝ) := mix p q s u^(D/u)
noncomputable def expandB (p D s u : ℝ) := p*(1+p)^(D*s/u)
noncomputable def expandC (p q D s u : ℝ) := expandA p q D s u + expandB p D s u
noncomputable def expandD (p q D s u : ℝ) :=
  mix p q (s+1) D^(1/(D*(s+1)*s))*edgeVal p q (s+1) u

noncomputable def groupRow (D c : ℝ) (g : ℝ → ℝ → ℝ) (S : Finset X) (k : X → ℝ) :=
  (if S.card = 0 then c^(1/D) else 1) * ∏ i ∈ S, g (S.card:ℝ) (k i)

noncomputable def pack (D c : ℝ) (g : ℝ → ℝ → ℝ) (T : Finset X)
    (S : X → Finset X) (k : X → ℝ) :=
  c^(((T.filter (fun j => (S j).card = 0)).card:ℝ)/D) *
    ∏ j ∈ T, ∏ i ∈ S j, g ((S j).card:ℝ) (k i)

noncomputable def spread (D : ℝ) (g : ℝ → ℝ → ℝ) (s u : ℝ) := g s u ^ (1/(D*s))

theorem pack_eq (D : ℝ) (hc : 0 < x) (g : ℝ → ℝ → ℝ) (T : Finset X) (S : X → Finset X)
    (k : X → ℝ) : pack D x g T S k = ∏ j ∈ T, groupRow D x g (S j) k := by
  unfold pack groupRow
  rw [prod_mul_distrib,← Finset.prod_filter,prod_const,rpow_prod_count hc]
  rw [show 1/D*((T.filter fun j => (S j).card = 0).card:ℝ) =
    ((T.filter fun j => (S j).card = 0).card:ℝ)/D by ring]

theorem expandA_eq (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (S : Finset X) {k : X → ℝ} (hk : ∀ i ∈ S, 0 < k i) :
    groupRow D ((1+q)^D) (spread D (expandA p q D)) S k = postRow p q S k := by
  rw [groupRow,postRow,bonus,one_div D,Real.rpow_rpow_inv (by positivity) hD.ne']
  refine congrArg₂ (· * ·) rfl (prod_congr rfl fun i hi => ?_)
  have hc := Finset.card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have hu := hk i hi
  rw [spread,expandA,edgeVal,← Real.rpow_mul
    (mix_pos hp.le hq.le (Nat.cast_nonneg _) hu.le).le]
  congr 1
  field_simp

theorem expandB_eq (hp : 0 < p) (hD : 0 < D)
    (S : Finset X) {k : X → ℝ} (hk : ∀ i ∈ S, 0 < k i) :
    groupRow D p (spread D (expandB p D)) S k = payRow p D S k := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S;simp [groupRow,payRow]
  have hc := Finset.card_pos.mpr h
  have he (i) (hi : i ∈ S) : spread D (expandB p D) S.card (k i) =
      p^(1/D/(S.card:ℝ))*(1+p)^(1/k i) := by
    have hu := hk i hi
    rw [spread,expandB,Real.mul_rpow hp.le (by positivity),← Real.rpow_mul (by positivity),
      show D*(S.card:ℝ)/k i*(1/(D*S.card)) = 1/k i by field_simp,show 1/D/(S.card:ℝ) = 1/(D*S.card) by ring]
  rw [groupRow,ite_eq_right hc.ne',one_mul,prod_congr rfl he,prod_mul_distrib,prod_const,
    rpow_prod_count hp,div_mul_cancel₀ _ (by positivity : (S.card:ℝ) ≠ 0),payRow]

theorem expandC_eq (hp : 0 < p) (hq : 0 < q) (_hD : 0 < D)
    {S : Finset X} (hs : S.Nonempty) {k : X → ℝ} (hk : ∀ i ∈ S, 0 < k i) :
    groupRow D ((1+q)^D+p) (spread D (expandC p q D)) S k = holdRow p q D S k := by
  have hc := Finset.card_pos.mpr hs
  have hv : 1 ≤ (S.card:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hh (i) (hi : i ∈ S) := mainLeft_pos hp hq (hk i hi) hv D
  rw [groupRow,ite_eq_right hc.ne',one_mul,holdRow,finite_prod_rpow _ _
    (fun i hi => (Real.rpow_pos_of_pos (hh i hi) _).le)]
  refine prod_congr rfl fun i hi => ?_
  rw [spread,← Real.rpow_mul (hh i hi).le,show 1/(S.card:ℝ)*(1/D) = 1/(D*S.card) by ring]
  rw [expandC,expandA,expandB,mainLeft,add_sub_cancel_right,
    show (S.card:ℝ)*(D/k i) = D*S.card/k i by ring,mul_comm _ p,add_comm]

theorem expandD_eq (hp : 0 < p) (hq : 0 < q) (hD : 0 < D) (S : Finset X) (k : X → ℝ) :
    groupRow D ((1+q)^D+p) (expandD p q D) S k = preRow p q D S k := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    simp only [groupRow,Finset.card_empty,ite_true,Finset.prod_empty,mul_one,preRow,edgeVal,mix,
      Nat.cast_zero,zero_add,Real.rpow_one]
    rw [show (1+q)^D+(1+p)-1 = (1+q)^D+p by ring]
  have hc := Finset.card_pos.mpr h
  have ht := mix_pos hp.le hq.le (by positivity : 0 ≤ (S.card:ℝ)+1) hD.le
  unfold groupRow expandD preRow
  rw [ite_eq_right hc.ne',one_mul,prod_mul_distrib,prod_const,rpow_prod_count ht,edgeVal,
    show 1/(D*((S.card:ℝ)+1)*S.card)*S.card = 1/(D*(S.card+1)) by field_simp]

theorem expanded_row (hp : 0 < p) (hq : 0 < q) {S : Finset X}
    {k : X → ℝ} (hd : (S.card:ℝ)+1 ≤ D) (hk : ∀ i ∈ S, 1 ≤ k i ∧ k i ≤ D) :
    midRow p q D S k ≤ groupRow D ((1+q)^D+p) (spread D (expandC p q D)) S k ∧
    groupRow D ((1+q)^D+p) (spread D (expandC p q D)) S k ≤ preRow p q D S k := by
  have hD : 0 < D := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    have h' := row_flat_eq hp hq hD (k := k) (S := ∅) (by simp)
    rw [h',← expandD_eq hp hq hD]
    simp [groupRow]
  have hh := prove_claim_29 X S k p q D h hp hq hd hk
  rw [expandC_eq hp hq hD h (fun i hi => one_pos.trans_le (hk i hi).1)]
  exact ⟨hh.1,hh.2.1⟩

theorem weight_total (T : Finset X) (ht : T.Nonempty) (S : X → Finset X) :
    ((T.filter fun j => (S j).card = 0).card:ℝ)/(T.card:ℝ) +
      (∑ j ∈ T, ∑ _i ∈ S j, 1/((T.card:ℝ)*(S j).card)) = 1 := by
  have hT := Finset.card_pos.mpr ht
  have hh (j : X) : (if (S j).card = 0 then 1 else 0)/(T.card:ℝ)+
      (∑ _i ∈ S j, 1/((T.card:ℝ)*(S j).card)) = 1/(T.card:ℝ) := by
    rw [sum_const,nsmul_eq_mul]
    split
    · rename_i hz;rw [hz,Nat.cast_zero,zero_mul,add_zero]
    rw [zero_div,zero_add]
    field_simp
  rw [← Finset.sum_boole,Finset.sum_div,← Finset.sum_add_distrib,
    sum_congr rfl (fun j _ => hh j),sum_const,nsmul_eq_mul,mul_one_div_cancel (by positivity)]

def claim_47 : Prop :=
  ∀ (X : Type) (T : Finset X) (S : X → Finset X) (k : X → ℝ) (p q : ℝ),
    T.Nonempty → 0 < p → 0 < q →
    let D := (T.card:ℝ)
    (∀ j ∈ T, ((S j).card:ℝ)+1 ≤ D) → (∀ j ∈ T, ∀ i ∈ S j, 1 ≤ k i ∧ k i ≤ D) →
    ((T.filter fun j => (S j).card = 0).card:ℝ)/D +
      (∑ j ∈ T, ∑ _i ∈ S j, 1/(D*(S j).card)) = 1 ∧
    let A := pack D ((1+q)^D) (spread D (expandA p q D)) T S k
    let B := pack D p (spread D (expandB p D)) T S k
    let C := pack D ((1+q)^D+p) (spread D (expandC p q D)) T S k
    let E := pack D ((1+q)^D+p) (expandD p q D) T S k
    A = (∏ j ∈ T, postRow p q (S j) k) ∧
    B = p*(∏ j ∈ T, ∏ i ∈ S j, (1+p)^(1/k i)) ∧
    A+B ≤ C ∧ C ≤ E ∧ E = (∏ j ∈ T, preRow p q D (S j) k)

theorem prove_claim_47 : claim_47 := by
  intro X T S k p q ht hp hq D hd hk
  have hD : 0 < D := by unfold D;exact_mod_cast Finset.card_pos.mpr ht
  have hk' (j) (hj : j ∈ T) (i) (hi : i ∈ S j) := one_pos.trans_le (hk j hj i hi).1
  refine ⟨weight_total T ht S,?_⟩
  dsimp only
  rw [pack_eq D (by positivity),pack_eq D hp,pack_eq D (by positivity),pack_eq D (by positivity),
    prod_congr rfl (fun j hj => expandA_eq hp hq hD (S j) (hk' j hj)),
    prod_congr rfl (fun j hj => expandB_eq hp hD (S j) (hk' j hj)),
    prod_congr rfl (fun j (_ : j ∈ T) => expandD_eq hp hq hD (S j) k)]
  have eB : (∏ j ∈ T, payRow p D (S j) k) = p*(∏ j ∈ T, ∏ i ∈ S j, (1+p)^(1/k i)) := by
    unfold payRow
    rw [prod_mul_distrib,root_prod_const T ht hp]
  rw [eB]
  have h (j) (hj : j ∈ T) := expanded_row (k := k) hp hq (hd j hj) (hk j hj)
  have hpos (j) (hj : j ∈ T) := (rows_pos hp hq hD (hk' j hj)).2.2.2
  refine ⟨rfl,rfl,(grid_holder ht S k hp hq hd hk).1.trans ?_,?_,rfl⟩
  · exact Finset.prod_le_prod₀ (fun j hj => (hpos j hj).le) (fun j hj => (h j hj).1)
  exact Finset.prod_le_prod₀ (fun j hj => (hpos j hj).le.trans (h j hj).1)
    (fun j hj => (h j hj).2)

noncomputable def vertexBound (S : Finset V) :=
  ∏ i ∈ S, ((indep (completeK (deg G S i) (deg G S i)) univ:ℝ)^(1/(2*(deg G S i:ℝ))))

theorem path4_deg (i : Fin 4) :
    deg (SimpleGraph.pathGraph 4) univ i = if i=0 ∨ i=3 then 1 else 2 := by
  have he : nb (SimpleGraph.pathGraph 4) univ i =
      univ.filter (fun j : Fin 4 => i.val+1=j.val ∨ j.val+1=i.val) := by
    ext j
    simp [nb_mem,SimpleGraph.pathGraph_adj]
  rw [deg,he]
  fin_cases i <;> decide

theorem path4_indep : indep (SimpleGraph.pathGraph 4) univ = 8 := by
  have he : (univ : Finset (Fin 4)).powerset.filter (stableIn (SimpleGraph.pathGraph 4)) =
      univ.powerset.filter (fun I : Finset (Fin 4) =>
        ∀ i ∈ I, ∀ j ∈ I, ¬ (i.val+1=j.val ∨ j.val+1=i.val)) := by
    ext I
    simp only [Finset.mem_filter,stableIn,SimpleGraph.pathGraph_adj]
  rw [indep,he]
  decide

def claim_48 : Prop :=
  let P := SimpleGraph.pathGraph 4
  noIso P univ ∧ indep P univ = 8 ∧ vertexBound P univ = √63 ∧
    ¬ (indep P univ:ℝ) ≤ vertexBound P univ ∧
    ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V), noIso G univ →
      (indep G univ:ℝ) ≤ vertexBound G univ)

theorem prove_claim_48 : claim_48 := by
  let P := SimpleGraph.pathGraph 4
  have hi : noIso P univ := by
    intro i _
    unfold P
    rw [path4_deg]
    split <;> decide
  have he : vertexBound P univ = √63 := by
    unfold vertexBound P
    simp only [path4_deg,fun a b => (prove_claim_38 a b).1]
    simp only [Fin.prod_univ_succ]
    norm_num
    rw [← mul_assoc,← mul_assoc,mul_right_comm _ _ ((3:ℝ)^(1/2:ℝ)),mul_right_comm _ _ ((3:ℝ)^(1/2:ℝ)),
      ← Real.rpow_add (by norm_num : (0:ℝ)<3),mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<7)]
    norm_num
    rw [← Real.sqrt_eq_rpow]
    symm
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
  have hn : ¬ (indep P univ:ℝ) ≤ vertexBound P univ := by
    rw [he,show indep P univ = 8 from path4_indep]
    norm_num [Real.sqrt_lt' (by norm_num : (0:ℝ) < 8)]
  exact ⟨hi,path4_indep,he,hn,fun h => hn (h _ P hi)⟩

noncomputable def shellG (w : V) (k : ℕ) := univ.filter (fun i => G.dist w i = k)

omit [DecidableEq V] in
theorem shell_mem {w i : V} {k : ℕ} : i ∈ shellG G w k ↔ G.dist w i = k := by
  simp [shellG]

omit [DecidableEq V] [Fintype V] in
theorem walk_faces (h : bigraph G L R) {i j : V} (f : G.Walk i j)
    (hs : ∀ u, u ∈ L ∨ u ∈ R) :
    (i ∈ L → (f.length % 2 = 0 ∧ j ∈ L ∨ f.length % 2 = 1 ∧ j ∈ R)) ∧
    (i ∈ R → (f.length % 2 = 0 ∧ j ∈ R ∨ f.length % 2 = 1 ∧ j ∈ L)) := by
  induction f with
  | nil => simp
  | @cons a b c hab f ih =>
    rw [SimpleGraph.Walk.length_cons]
    constructor
    · intro ha
      rcases ih.2 ((hs b).resolve_left (fun hb => h.2.1 a ha b hb hab)) with ⟨he,hc⟩|⟨he,hc⟩
      · exact .inr ⟨by omega,hc⟩
      · exact .inl ⟨by omega,hc⟩
    intro ha
    rcases ih.1 ((hs b).resolve_right (fun hb => h.2.2 a ha b hb hab)) with ⟨he,hc⟩|⟨he,hc⟩
    · exact .inr ⟨by omega,hc⟩
    · exact .inl ⟨by omega,hc⟩

theorem distance_face (h : bigraph G L R) (hu : L ∪ R = univ) (hc : G.Connected)
    {w : V} (hw : w ∈ L) (i : V) :
    G.dist w i % 2 = 0 ∧ i ∈ L ∨ G.dist w i % 2 = 1 ∧ i ∈ R := by
  obtain ⟨f,hf⟩ := hc.exists_walk_length_eq_dist w i
  rw [← hf]
  exact (walk_faces G h f (fun u => Finset.mem_union.mp (hu.symm ▸ mem_univ u))).1 hw

theorem distance_step (h : bigraph G L R) (hu : L ∪ R = univ) (hc : G.Connected)
    {w : V} (hw : w ∈ L) {a b : V} (he : G.Adj a b) :
    G.dist w a + 1 = G.dist w b ∨ G.dist w b + 1 = G.dist w a := by
  have h1 := hc.dist_triangle (u := w) (v := a) (w := b)
  have h2 := hc.dist_triangle (u := w) (v := b) (w := a)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr he] at h1
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr he.symm] at h2
  rcases distance_face G h hu hc hw a with ⟨ha,ha'⟩|⟨ha,ha'⟩ <;>
    rcases distance_face G h hu hc hw b with ⟨hb,hb'⟩|⟨hb,hb'⟩
  · exact (h.2.1 a ha' b hb' he).elim
  · omega
  · omega
  exact (h.2.2 a ha' b hb' he).elim

def claim_49 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L R : Finset V) (w : V),
    G.Connected → bigraph G L R → L ∪ R = univ → w ∈ L →
    shellG G w 0 = {w} ∧ shellG G w 1 = nb G univ w ∧
    (∀ k, stableIn G (shellG G w k) ∧ shellG G w (2*k) ⊆ L ∧ shellG G w (2*k+1) ⊆ R) ∧
    (∀ a b, G.Adj a b → ∃ k, a ∈ shellG G w k ∧ b ∈ shellG G w (k+1) ∨
      b ∈ shellG G w k ∧ a ∈ shellG G w (k+1)) ∧
    ∀ k, ∀ a ∈ shellG G w (k+1),
      nb G univ a = nb G (shellG G w k) a ∪ nb G (shellG G w (k+2)) a ∧
      deg G (shellG G w k) a + deg G (shellG G w (k+2)) a = deg G univ a

theorem prove_claim_49 : claim_49 := by
  intro V _ _ G L R w hc h hu hw
  have step := fun {a b} (he : G.Adj a b) => distance_step G h hu hc hw he
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext i
    rw [shell_mem,hc.dist_eq_zero_iff,Finset.mem_singleton,eq_comm]
  · ext i
    simp [shell_mem,nb_mem,SimpleGraph.dist_eq_one_iff_adj]
  · intro k
    refine ⟨?_,?_,?_⟩
    · intro a ha b hb e
      have he := step e
      rw [shell_mem] at ha hb
      omega
    · intro i hi
      rw [shell_mem] at hi
      rcases distance_face G h hu hc hw i with ha|⟨he,_⟩
      · exact ha.2
      omega
    intro i hi
    rw [shell_mem] at hi
    rcases distance_face G h hu hc hw i with ⟨he,_⟩|ha
    · omega
    exact ha.2
  · intro a b e
    rcases step e with h1|h1
    · exact ⟨_,.inl ⟨(shell_mem G).mpr rfl,(shell_mem G).mpr h1.symm⟩⟩
    exact ⟨_,.inr ⟨(shell_mem G).mpr rfl,(shell_mem G).mpr h1.symm⟩⟩
  intro k a ha
  rw [shell_mem] at ha
  have he : nb G univ a = nb G (shellG G w k) a ∪ nb G (shellG G w (k+2)) a := by
    ext b
    simp only [nb_mem,Finset.mem_univ,true_and,Finset.mem_union,shell_mem,← or_and_right]
    exact ⟨fun e => ⟨by have := step e;omega,e⟩, And.right⟩
  refine ⟨he,?_⟩
  have hd : Disjoint (nb G (shellG G w k) a) (nb G (shellG G w (k+2)) a) := by
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    rw [nb_mem,shell_mem] at hb hb'
    omega
  rw [deg,deg,deg,he,card_union_of_disjoint hd]

def pathSide (n r : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val % 2 = r)

theorem path_split (n : ℕ) :
    bigraph (SimpleGraph.pathGraph n) (pathSide n 1) (pathSide n 0) ∧
    pathSide n 1 ∪ pathSide n 0 = univ := by
  have hs (k : ℕ) : stableIn (SimpleGraph.pathGraph n) (pathSide n k) := by
    intro a ha b hb he
    simp only [pathSide,Finset.mem_filter] at ha hb
    rw [SimpleGraph.pathGraph_adj] at he
    omega
  refine ⟨⟨Finset.disjoint_left.mpr ?_,hs 1,hs 0⟩,?_⟩
  · intro i ha hb
    simp only [pathSide,Finset.mem_filter] at ha hb
    omega
  ext i
  simp only [pathSide,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  omega

theorem path4_top : maximumAt (SimpleGraph.pathGraph 4) univ 1 := by
  refine ⟨mem_univ _,fun i _ => ?_⟩
  rw [path4_deg,path4_deg]
  fin_cases i <;> decide

def claim_50 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L R : Finset V) (w : V),
    G.Connected → bigraph G L R → L ∪ R = univ → w ∈ L → maximumAt G univ w →
    ∀ k : ℕ, shellG G w (k+1) = univ.filter (fun i => nb G univ i ⊆ shellG G w k)

theorem refute_claim_50 : ¬ claim_50 := by
  intro h
  have hc := SimpleGraph.connected_pathGraph.mpr (by decide : 4 ≠ 0)
  have he := h _ _ _ _ 1 hc (path_split 4).1 (path_split 4).2 (by decide) path4_top 0
  have hx : (2:Fin 4) ∈ shellG (SimpleGraph.pathGraph 4) 1 1 := by
    rw [shell_mem,SimpleGraph.dist_eq_one_iff_adj,SimpleGraph.pathGraph_adj]
    decide
  rw [he,Finset.mem_filter] at hx
  have hv := hx.2 (show (3:Fin 4) ∈ nb (SimpleGraph.pathGraph 4) univ 2 by
    rw [nb_mem,SimpleGraph.pathGraph_adj];decide)
  rw [shell_mem,hc.dist_eq_zero_iff] at hv
  exact (by decide : (1:Fin 4) ≠ 3) hv

def claim_51 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L R : Finset V) (w : V),
    G.Connected → bigraph G L R → L ∪ R = univ → w ∈ L → maximumAt G univ w →
    2 ≤ deg G univ w → ∀ v ∈ shellG G w 1,
    1/((deg G univ w:ℝ)*deg G univ v) =
      ∑ _u ∈ nb G (shellG G w 2) v, 1/((deg G univ w:ℝ)*deg G univ v*((deg G univ v:ℝ)-1))

theorem refute_claim_51 : ¬ claim_51 := by
  intro h
  have hc := SimpleGraph.connected_pathGraph.mpr (by decide : 4 ≠ 0)
  have he := h _ _ _ _ 1 hc (path_split 4).1 (path_split 4).2 (by decide) path4_top
    (by rw [path4_deg];decide) 0 (by rw [shell_mem,SimpleGraph.dist_eq_one_iff_adj,SimpleGraph.pathGraph_adj];decide)
  have hn : nb (SimpleGraph.pathGraph 4) (shellG (SimpleGraph.pathGraph 4) 1 2) 0 = ∅ := by
    ext i
    rw [nb_mem,SimpleGraph.pathGraph_adj,shell_mem]
    simp only [Finset.notMem_empty,iff_false]
    rintro ⟨hd,hi⟩
    have hx : i = 1 := by omega
    rw [hx,SimpleGraph.dist_self] at hd
    omega
  rw [hn,Finset.sum_empty,path4_deg,path4_deg] at he
  norm_num at he

omit [DecidableEq V] [Fintype V] in
theorem share_exp_defined (D : ℝ) (hD : 0 < D) (d : ℕ) (hd : 2 ≤ d) (S : Finset V) (hs : S.card + 1 = d) :
    1/(D*d) = ∑ _i ∈ S, 1/(D*d*((d:ℝ)-1)) := by
  have hp : (S.card:ℝ) ≠ 0 := by exact_mod_cast (by omega : S.card ≠ 0)
  rw [Finset.sum_const,nsmul_eq_mul,← hs,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  field_simp

theorem path_nb {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    nb (SimpleGraph.pathGraph n) S i =
      S.filter fun j => i.val+1=j.val ∨ j.val+1=i.val := by
  ext j
  simp only [nb_mem,SimpleGraph.pathGraph_adj,Finset.mem_filter]

theorem path_walk {n : ℕ} {i j : Fin n} (f : (SimpleGraph.pathGraph n).Walk i j) :
    j.val ≤ i.val + f.length := by
  induction f with
  | nil => simp
  | cons h _ ih =>
    rw [SimpleGraph.pathGraph_adj] at h
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem path_radius {n : ℕ} (hn : 5 ≤ n) (w : Fin n) (hw : w.val = 1) (i : Fin n) :
    (SimpleGraph.pathGraph n).dist w i ≤ 3 ↔ i.val < 5 := by
  have hc := SimpleGraph.connected_pathGraph.mpr (show n ≠ 0 by omega)
  constructor
  · intro he
    obtain ⟨f,hf⟩ := hc.exists_walk_length_eq_dist w i
    have := path_walk f
    omega
  intro hi
  let x : Fin n := ⟨2,by omega⟩
  let y : Fin n := ⟨3,by omega⟩
  have hx : (SimpleGraph.pathGraph n).dist w x = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl (by simp [x,hw])))
  have hy : (SimpleGraph.pathGraph n).dist x y = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  by_cases he : i.val = 1
  · rw [show i=w from Fin.ext (he.trans hw.symm),SimpleGraph.dist_self]
    decide
  by_cases hj : i.val ≤ 2
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (show (SimpleGraph.pathGraph n).Adj w i by
      rw [SimpleGraph.pathGraph_adj];omega)]
    decide
  have hb := hc.dist_triangle (u := w) (v := x) (w := y)
  by_cases hk : i.val = 3
  · rw [show i=y from Fin.ext hk]
    omega
  have he' : (SimpleGraph.pathGraph n).dist y i = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl (by
      change 3+1=i.val
      omega)))
  have := hc.dist_triangle (u := w) (v := y) (w := i)
  omega

noncomputable def reducedBoth (w : V) := (jCount G (univ.erase w) + jCount G (restV G univ w)) / jCount G univ

theorem reducedBoth_eq (h : bigraph G L R) (hu : L ∪ R = univ) {w : V} (hw : w ∈ L)
    (hd : 0 < deg G R w) :
    reducedBoth G w = (firstDrop G L R 1 1 w + secondDrop G L R 1 1 w) / orig G L R 1 1 w := by
  have h1 := bi_sub G h (Finset.erase_subset w L) (Finset.Subset.refl R)
  have h2 := bi_sub G h (Finset.erase_subset w L) (show outsideR G R w ⊆ R from Finset.sdiff_subset)
  have hu' : 0 < untouched G L R 1 1 w := blockG_pos G L R one_pos one_pos _ _
  rw [reducedBoth,← ub_one,← ub_one,← ub_one,← hu,bi_erase G h hw,bi_rest G h hw,
    ub_side G one_pos h1,ub_side G one_pos h2,ub_side G one_pos h,bound_after,
    bound_rest G L R one_pos one_pos w,bound_factor G hw hd,← mul_add,
    mul_div_mul_left _ _ hu'.ne']

theorem path5_reduced :
    maximumAt (SimpleGraph.pathGraph 5) univ 1 ∧
    reducedBoth (SimpleGraph.pathGraph 5) 1 =
      (2 * edgeVal 1 1 1 2 + edgeVal 1 1 1 1 / edgeVal 1 1 2 1) /
      (edgeVal 1 1 1 2 * (edgeVal 1 1 2 2 * edgeVal 1 1 2 2)) := by
  let L := pathSide 5 1
  let R := pathSide 5 0
  let P := SimpleGraph.pathGraph 5
  have h (S : Finset (Fin 5)) (i : Fin 5) : nb P S i = S.filter (fun j =>
      i.val+1=j.val ∨ j.val+1=i.val) := path_nb S i
  have hn : nb P R 1 = {0,2} := by rw [h];decide
  have hd : deg P R 1 = 2 := by rw [deg,h];decide
  have ht : outsideR P R 1 = {4} := by rw [outsideR,hn];decide
  have hl : L.erase 1 = {3} := by decide
  have hh : nb P {4} 3 = {4} := by rw [h];decide
  have hx : deg P {4} 3 = 1 := by rw [deg,h];decide
  have h3 : deg P R 3 = 2 := by rw [deg,h];decide
  have h4 : deg P L 4 = 1 := by rw [deg,h];decide
  have h0 : shadows P L 1 0 = ∅ := by rw [shadows,h];decide
  have h2 : shadows P L 1 2 = {3} := by rw [shadows,h];decide
  have hc : cutRatio P L R 1 1 1 3 = edgeVal 1 1 1 1 / edgeVal 1 1 2 1 := by
    simp only [cutRatio,ht,rowG,hx,h3,hh,h4,Finset.prod_singleton,bonus]
    norm_num
  change maximumAt P _ _ ∧ reducedBoth P 1 = _
  constructor
  · refine ⟨mem_univ _,fun i _ => ?_⟩
    rw [deg,deg,h,h]
    fin_cases i <;> decide
  rw [reducedBoth_eq P (L := L) (R := R) (path_split 5).1 (path_split 5).2
    (show (1:Fin 5) ∈ L by decide) (by rw [hd];decide)]
  have hor : orig P L R 1 1 1 =
      edgeVal 1 1 1 2 * (edgeVal 1 1 2 2 * edgeVal 1 1 2 2) := by
    rw [orig,hn,Finset.prod_pair (by decide : (0:Fin 5) ≠ 2),h0,h2,hd]
    simp only [preRow,Finset.prod_empty,Finset.prod_singleton,Finset.card_empty,Finset.card_singleton,h3]
    norm_num
  have hfo : firstDrop P L R 1 1 1 = 2 * edgeVal 1 1 1 2 := by
    rw [firstDrop,hn,Finset.prod_pair (by decide : (0:Fin 5) ≠ 2),h0,h2]
    simp only [postRow,Finset.prod_empty,Finset.prod_singleton,Finset.card_empty,Finset.card_singleton,h3]
    norm_num [bonus]
  rw [hor,hfo,secondDrop,hl,Finset.prod_singleton,hc]

theorem path6_reduced :
    maximumAt (SimpleGraph.pathGraph 6) univ 1 ∧
    reducedBoth (SimpleGraph.pathGraph 6) 1 =
      (2 * edgeVal 1 1 1 2 + edgeVal 1 1 1 2 / edgeVal 1 1 2 2) /
      (edgeVal 1 1 1 2 * (edgeVal 1 1 2 2 * edgeVal 1 1 2 2)) := by
  let L := pathSide 6 1
  let R := pathSide 6 0
  let P := SimpleGraph.pathGraph 6
  have h (S : Finset (Fin 6)) (i : Fin 6) : nb P S i = S.filter (fun j =>
      i.val+1=j.val ∨ j.val+1=i.val) := path_nb S i
  have hn : nb P R 1 = {0,2} := by rw [h];decide
  have hd : deg P R 1 = 2 := by rw [deg,h];decide
  have ht : outsideR P R 1 = {4} := by rw [outsideR,hn];decide
  have hl : L.erase 1 = {3,5} := by decide
  have hh : nb P {4} 3 = {4} := by rw [h];decide
  have hx : deg P {4} 3 = 1 := by rw [deg,h];decide
  have h3 : deg P R 3 = 2 := by rw [deg,h];decide
  have h4 : deg P L 4 = 2 := by rw [deg,h];decide
  have h0 : shadows P L 1 0 = ∅ := by rw [shadows,h];decide
  have h2 : shadows P L 1 2 = {3} := by rw [shadows,h];decide
  have hc : cutRatio P L R 1 1 1 3 = edgeVal 1 1 1 2 / edgeVal 1 1 2 2 := by
    simp only [cutRatio,ht,rowG,hx,h3,hh,h4,Finset.prod_singleton,bonus]
    norm_num
  have h5 : cutRatio P L R 1 1 1 5 = 1 := by
    have hb : deg P {4} 5 = deg P R 5 := by rw [deg,deg,h,h];decide
    simp only [cutRatio,ht,rowG,hb]
    exact div_self (rowG_pos P _ _ one_pos one_pos _ _).ne'
  change maximumAt P _ _ ∧ reducedBoth P 1 = _
  constructor
  · refine ⟨mem_univ _,fun i _ => ?_⟩
    rw [deg,deg,h,h]
    fin_cases i <;> decide
  rw [reducedBoth_eq P (L := L) (R := R) (path_split 6).1 (path_split 6).2
    (show (1:Fin 6) ∈ L by decide) (by rw [hd];decide)]
  have hor : orig P L R 1 1 1 =
      edgeVal 1 1 1 2 * (edgeVal 1 1 2 2 * edgeVal 1 1 2 2) := by
    rw [orig,hn,Finset.prod_pair (by decide : (0:Fin 6) ≠ 2),h0,h2,hd]
    simp only [preRow,Finset.prod_empty,Finset.prod_singleton,Finset.card_empty,Finset.card_singleton,h3]
    norm_num
  have hfo : firstDrop P L R 1 1 1 = 2 * edgeVal 1 1 1 2 := by
    rw [firstDrop,hn,Finset.prod_pair (by decide : (0:Fin 6) ≠ 2),h0,h2]
    simp only [postRow,Finset.prod_empty,Finset.prod_singleton,Finset.card_empty,Finset.card_singleton,h3]
    norm_num [bonus]
  rw [hor,hfo,secondDrop,hl,Finset.prod_pair (by decide : (3:Fin 6) ≠ 5),hc,h5,mul_one]

def ballAgree {U : Type} (H : SimpleGraph U) (w : V) (x : U) (f : V → U) : Prop :=
  f w = x ∧ Set.BijOn f {a | G.dist w a ≤ 3} {a | H.dist x a ≤ 3} ∧
  ∀ i j, G.dist w i ≤ 3 → G.dist w j ≤ 3 → (G.Adj i j ↔ H.Adj (f i) (f j))

def claim_52 : Prop :=
  ∀ (V U : Type) [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (G : SimpleGraph V) (H : SimpleGraph U) (w : V) (x : U) (f : V → U),
    G.Connected → H.Connected →
    (∃ L R, bigraph G L R ∧ L ∪ R = univ) → (∃ L R, bigraph H L R ∧ L ∪ R = univ) →
    maximumAt G univ w → maximumAt H univ x → ballAgree G H w x f →
    reducedBoth G w = reducedBoth H x

theorem refute_claim_52 : ¬ claim_52 := by
  intro h
  have hb : ballAgree (SimpleGraph.pathGraph 5) (SimpleGraph.pathGraph 6) 1 1 Fin.castSucc := by
    have h5 := path_radius (by decide : 5 ≤ 5) 1 rfl
    have h6 := path_radius (by decide : 5 ≤ 6) 1 rfl
    refine ⟨rfl,⟨fun i _ => (h6 _).mpr i.isLt,(Fin.castSucc_injective _).injOn,?_⟩,?_⟩
    · intro i hi
      have hi' := (h6 i).mp hi
      exact ⟨⟨i.val,hi'⟩,(h5 _).mpr hi',Fin.ext rfl⟩
    intro a b _ _
    rw [SimpleGraph.pathGraph_adj,SimpleGraph.pathGraph_adj]
    rfl
  have he := h _ _ _ _ _ _ _ (SimpleGraph.connected_pathGraph.mpr (by decide))
    (SimpleGraph.connected_pathGraph.mpr (by decide))
    ⟨_,_,path_split 5⟩ ⟨_,_,path_split 6⟩ path5_reduced.1 path6_reduced.1 hb
  have ht (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b) := edgeVal_pos zero_le_one zero_le_one ha hb'
  have hd : 0 < edgeVal 1 1 1 2 * (edgeVal 1 1 2 2 * edgeVal 1 1 2 2) :=
    mul_pos (ht _ _ zero_le_one (by norm_num)) (mul_pos (ht _ _ (by norm_num) (by norm_num))
      (ht _ _ (by norm_num) (by norm_num)))
  rw [path5_reduced.2,path6_reduced.2,div_left_inj₀ hd.ne',add_right_inj] at he
  have hc := congrArg (fun z : ℝ => z^4) he
  norm_num [edgeVal,mix,Real.rpow_two] at hc
  simp only [div_pow,rpow_prod_count (by norm_num : (0:ℝ)<5),rpow_prod_count (by norm_num : (0:ℝ)<7)] at hc
  norm_num [Real.rpow_two] at hc

def claim_53 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L R : Finset V) (w : V),
    G.Connected → bigraph G L R → L ∪ R = univ → w ∈ L →
    let B := shellG G w 2
    let E := fun i => nb G (shellG G w 1) i
    let F := fun i => nb G (shellG G w 3) i
    let I := B.filter (fun i => nb G univ i ⊆ shellG G w 1)
    let d := fun i => (deg G univ i:ℝ)
    (∀ i ∈ B, i ∈ I ↔ F i = ∅) ∧
    (∑ i ∈ B \ I, (1-((F i).card:ℝ)/d i)) = (∑ i ∈ B \ I, ((E i).card:ℝ)/d i) ∧
    (∑ i ∈ B \ I, ((E i).card:ℝ)/d i) =
      (∑ i ∈ B, ∑ _j ∈ E i, 1/d i) - I.card

theorem prove_claim_53 : claim_53 := by
  intro V _ _ G L R w hc h hu hw B E F I d
  have he (i) (hi : i ∈ B) := (prove_claim_49 V G L R w hc h hu hw).2.2.2.2 1 i hi
  have hd (i) (hi : i ∈ B) : (E i).card + (F i).card = deg G univ i := (he i hi).2
  have hp (i) (hi : i ∈ B) : 0 < d i := by
    have hx : i ≠ w := by
      change i ∈ shellG G w 2 at hi
      rw [shell_mem] at hi
      intro eq
      rw [eq,SimpleGraph.dist_self] at hi
      omega
    have hj : 0 < deg G univ i := by
      obtain ⟨f,_⟩ := hc.exists_walk_length_eq_dist i w
      cases f with
      | nil => exact (hx rfl).elim
      | cons e _ => exact deg_pos G (mem_univ _) e
    unfold d
    exact_mod_cast hj
  have hiI (i) (hi : i ∈ B) : i ∈ I ↔ F i = ∅ := by
    constructor
    · intro hi'
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have h1 := (Finset.mem_filter.mp hi').2 ((nb_mem G).mpr ⟨mem_univ _,((nb_mem G).mp hj).2⟩)
      have h3 := ((nb_mem G).mp hj).1
      rw [shell_mem] at h1 h3
      omega
    intro hi'
    refine Finset.mem_filter.mpr ⟨hi,?_⟩
    have ha : nb G univ i = E i ∪ F i := (he i hi).1
    rw [ha,hi',Finset.union_empty]
    exact nb_sub G _ _
  refine ⟨hiI,Finset.sum_congr rfl ?_,?_⟩
  · intro i hi
    have hu' := (Finset.mem_sdiff.mp hi).1
    have h0 := hp i hu'
    have h1 : ((E i).card:ℝ) + (F i).card = d i := by unfold d;exact_mod_cast hd i hu'
    field_simp
    linarith
  have hs : I ⊆ B := Finset.filter_subset _ _
  have hh (i) (hi : i ∈ I) : ((E i).card:ℝ) / d i = 1 := by
    have h0 := hp i (hs hi)
    have he' := hd i (hs hi)
    rw [(hiI i (hs hi)).mp hi,Finset.card_empty,add_zero] at he'
    rw [he']
    exact div_self h0.ne'
  rw [Finset.sum_sdiff_eq_sub hs,Finset.sum_congr rfl hh]
  simp [Finset.sum_const,div_eq_mul_inv]

def claim_54 : Prop :=
  ∀ a b c d : ℝ, 0 ≤ b → b ≤ a → 0 ≤ d → d ≤ c →
    ((a*c+1)/(b*c+1) ≥ (a*d+1)/(b*d+1) ↔ 0 ≤ (a-b)*(c-d)) ∧
    (a*c+1)/(b*c+1) ≥ (a*d+1)/(b*d+1)

theorem prove_claim_54 : claim_54 := by
  intro a b c d hb hab hd hdc
  have hc := hd.trans hdc
  have he := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hdc)
  have h : (a*c+1)/(b*c+1) ≥ (a*d+1)/(b*d+1) := by
    rw [ge_iff_le,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact ⟨iff_of_true h he,h⟩

def claim_55 : Prop :=
  (∀ D p x : ℝ, 1 ≤ D → 0 < p → 0 < x → x < D →
    deriv (testG p D) x =
      compK p D / compK p x * (p/x-(x*p+1)*log (x*p+1)/x^2) -
      compK p (D+1) / compK p (x+1) * (p/(x+1)-((x+1)*p+1)*log ((x+1)*p+1)/(x+1)^2) ∧
    deriv (testG p D) x < 0) ∧
  (∀ y : ℝ, 0 < y → 0 < (y+1)*log (y+1)-y ∧ log (1/(y+1)) < 1/(y+1)-1) ∧
  (∀ y : ℝ, 0 ≤ y → 0 ≤ (y+2)*log (y+1)-2*y ∧
    deriv (fun t => (t+2)*log (t+1)-2*t) y = (y+2)/(y+1)+log (y+1)-2 ∧
    (y+2)/(y+1)+log (y+1)-2 = 1/(y+1)-1-log (1/(y+1)) ∧ 0 ≤ 1/(y+1)-1-log (1/(y+1)))

theorem prove_claim_55 : claim_55 := by
  refine ⟨?_,?_,?_⟩
  · intro D p x _ hp hx hD
    refine ⟨?_,testG_dec hp hx hD⟩
    rw [(testG_deriv hp hx D).deriv,rateL,rateL]
    ring
  · intro y hy
    exact ⟨cmul_log_pos hy,Real.log_lt_sub_one_of_pos (by positivity)
      (by rw [one_div,inv_ne_one];linarith)⟩
  intro y hy
  have hy' : 0 < y+1 := by linarith
  refine ⟨cmul_log_two hy,?_,?_,sub_nonneg.mpr (Real.log_le_sub_one_of_pos (by positivity))⟩
  · rw [(((hasDerivAt_id' y).add_const 2).fun_mul (((hasDerivAt_id' y).add_const 1).log hy'.ne') |>.fun_sub
      ((hasDerivAt_id' y).const_mul 2)).deriv]
    ring
  rw [one_div,Real.log_inv]
  field_simp
  ring

noncomputable def coordRatio (S : Finset V) (d : V → ℝ) (p x : ℝ) :=
  (rootL p x * (∏ i ∈ S, rootL p (d i)) + p) /
    (rootL p (x+1) * (∏ i ∈ S, rootL p (d i+1)))

def claim_56 : Prop :=
  ∀ (V : Type) (S : Finset V) (d : V → ℝ) (p x : ℝ),
    let D := (S.card:ℝ)+1
    0 < p → 1 ≤ x → x ≤ D → (∀ i ∈ S, 1 ≤ d i ∧ d i ≤ D) →
    let C := ∏ i ∈ S, rootL p (d i)
    let F := coordRatio S d p x / coordRatio S d p D
    let T := (rootL p x * compK p D + p)/(compK p (D+1)*rootL p (x+1))
    F = (rootL p x*C+p)/(rootL p D*C+p)*(rootL p (D+1)/rootL p (x+1)) ∧
    F ≥ (rootL p x*(∏ _i ∈ S, rootL p D)+p)/(rootL p D*(∏ _i ∈ S, rootL p D)+p)*
      (rootL p (D+1)/rootL p (x+1)) ∧
    (rootL p x*(∏ _i ∈ S, rootL p D)+p)/(rootL p D*(∏ _i ∈ S, rootL p D)+p)*
      (rootL p (D+1)/rootL p (x+1)) = T ∧
    coordRatio S d p x ≥ coordRatio S d p D ∧ coordRatio S (fun _ => D) p D = rootL p (D+1)

theorem prove_claim_56 : claim_56 := by
  intro V S d p x D hp hx hxD hd C F T
  have hD := hx.trans hxD
  have hx' := one_pos.trans_le hx
  have hD' := one_pos.trans_le hD
  have ha := rootL_pos hp hx'
  have hb := rootL_pos hp hD'
  have hc := rootL_pos hp (show 0 < x+1 by positivity)
  have he := rootL_pos hp (show 0 < D+1 by positivity)
  have hi (i) (hs : i ∈ S) := one_pos.trans_le (hd i hs).1
  have hC : 0 < C := prod_pos (fun i hs => rootL_pos hp (hi i hs))
  have hC' : 0 < ∏ i ∈ S, rootL p (d i+1) := prod_pos
    (fun i hs => rootL_pos hp (add_pos (hi i hs) one_pos))
  have hf : F = (rootL p x*C+p)/(rootL p D*C+p)*(rootL p (D+1)/rootL p (x+1)) := by
    unfold F coordRatio
    change (rootL p x*C+p)/_ / ((rootL p D*C+p)/_) = _
    field_simp
  have hm := compK_pos hp hD'
  have hg := compK_pos hp (show 0 < D+1 by positivity)
  have hprod : (∏ _i ∈ S, rootL p D) = compK p D := by
    rw [prod_const]
    exact rootL_succ_pow _ hp _
  have hz : rootL p D * compK p D + p = rootL p (D+1)*compK p (D+1) := by
    rw [rootL_compK hp hD',rootL_compK hp (by positivity)]
    ring
  have h2 : F ≥ (rootL p x * compK p D+p)/(rootL p D * compK p D+p)*
      (rootL p (D+1)/rootL p (x+1)) := by
    have hh : compK p D ≤ C := by
      rw [← hprod]
      exact Finset.prod_le_prod₀ (fun _ _ => hb.le) (fun i hs =>
        (rootL_anti hp).antitoneOn (hi i hs) hD' (hd i hs).2)
    rw [hf,ge_iff_le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_nonneg (mul_nonneg hp.le
      (sub_nonneg.mpr ((rootL_anti hp).antitoneOn hx' hD' hxD))) (sub_nonneg.mpr hh)
    linarith
  have h3 : (rootL p x * compK p D+p)/(rootL p D * compK p D+p)*
      (rootL p (D+1)/rootL p (x+1)) = T := by
    rw [hz]
    unfold T
    field_simp
  rw [hprod]
  refine ⟨hf,h2,h3,?_,?_⟩
  · have hT : 1 ≤ T := by
      unfold T
      rw [le_div_iff₀ (by positivity),one_mul,mul_comm (rootL p x)]
      exact (prove_claim_7 p D x hp hD hx hxD).1
    have he' : 0 < coordRatio S d p D := div_pos (add_pos (mul_pos hb hC) hp) (mul_pos he hC')
    exact (one_le_div he').mp (hT.trans (h3 ▸ h2))
  rw [coordRatio,hprod,hz,prod_const]
  have h5 : rootL p (D+1) * rootL p (D+1)^S.card = compK p (D+1) := by
    rw [← pow_succ',show D+1=((S.card+1:ℕ):ℝ)+1 by simp [D],rootL_succ_pow _ hp]
  rw [h5,mul_div_cancel_right₀ _ hg.ne']

def claim_57 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) (p : ℝ),
    G.Connected → maximumAt G univ w → 0 < p →
    let S := (univ : Finset V)
    let B := layer2 G S w
    let T := restV G S w
    let U := ∏ i ∈ B, rootL p (deg G S i+1)
    let A := ∏ i ∈ B, rootL p (deg G T i+1)
    let C := rootL p (deg G S w+1)*beforeL G S w p
    let D := afterL G S w p
    low G (S.erase w) p = D * (∏ i ∈ T, rootL p (deg G S i+1)) ∧
    (low G (S.erase w) p + p*low G T p ≥ low G S p ↔
      D*U+p*A ≥ C*U) ∧ D*U+p*A ≥ C*U ∧
    (∀ i ∈ B, deg G T i < deg G S i ∧
      rootL p (deg G T i+1) > rootL p (deg G S i+1)) ∧
    (indPoly G S p = low G S p → B = ∅ ∧
      (∀ i ∈ nb G S w, deg G S i = deg G S w) ∧ ∀ i j, i ≠ j → G.Adj i j)

theorem prove_claim_57 : claim_57 := by
  intro V _ _ G w p hc hm hp S B T U A C D
  let M := ∏ i ∈ T \ B, rootL p (deg G S i+1)
  have hM : 0 < M := prod_pos (fun _ _ => rootL_pos hp (by positivity))
  have hr : remoteL G S w p = M * U := (Finset.prod_sdiff (layer2_sub G S w)).symm
  have he : low G (S.erase w) p = D * remoteL G S w p := by
    rw [(low_factor G hm.1 p).2,mul_comm]
  have ht : low G S p = C*(M*U) := by
    rw [(low_factor G hm.1 p).1,hr]
    unfold C
    ring
  have ha : low G T p = A*M := low_rest_factor G S w p
  have hs : low G (S.erase w) p + p*low G T p ≥ low G S p ↔ D*U+p*A ≥ C*U := by
    rw [he,ht,ha,hr,show D*(M*U)+p*(A*M) = (D*U+p*A)*M by ring,
      show C*(M*U)=C*U*M by ring,ge_iff_le,ge_iff_le,mul_le_mul_iff_left₀ hM]
  refine ⟨he,hs,hs.mp (low_step G hm hp).1,?_,?_⟩
  · intro i hi
    have hd : deg G T i < deg G S i := by
      apply Finset.card_lt_card
      refine ⟨nb_mono G (show T ⊆ S from Finset.sdiff_subset) i,?_⟩
      intro hf
      obtain ⟨j,hj,hij⟩ := ((layer2_mem G).mp hi).2
      exact ((rest_mem G).mp (nb_sub G T i (hf ((nb_mem G).mpr
        ⟨(nb_mem G |>.mp hj).1,hij⟩)))).2.2 ((nb_mem G).mp hj).2
    exact ⟨hd,rootL_anti hp (show (0:ℝ) < deg G T i+1 by positivity)
      (show (0:ℝ) < deg G S i+1 by positivity) (by exact_mod_cast Nat.succ_lt_succ hd)⟩
  intro eq
  have h := (lower_all G S hp).2.mp eq
  have hjoin (i j : V) (f : G.Walk i j) : closedN G S i = closedN G S j := by
    induction f with
    | nil => rfl
    | cons e _ ih => exact (h _ (mem_univ _) _ (mem_univ _) e).trans ih
  have hc' (i j : V) (hne : i ≠ j) : G.Adj i j := by
    obtain ⟨f,_⟩ := hc.exists_walk_length_eq_dist i j
    have hj : j ∈ closedN G S i := by rw [hjoin i j f,closed_mem];exact .inl rfl
    exact (((closed_mem G).mp hj).resolve_left (Ne.symm hne)).2
  refine ⟨?_,?_,hc'⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hi' := (rest_mem G).mp (layer2_sub G S w hi)
    exact hi'.2.2 (hc' w i (Ne.symm hi'.2.1))
  intro i _
  have hh := hjoin i w (Classical.choose (hc.exists_walk_length_eq_dist i w))
  have := congrArg Finset.card hh
  rw [closed_card,closed_card] at this
  omega

noncomputable def limitedProducts (A : Finset ℝ) : ℕ → Finset ℝ
  | 0 => {1}
  | n+1 => insert 1 ((A ×ˢ limitedProducts A n).image fun z => z.1*z.2)

omit [DecidableEq V] [Fintype V] in
theorem limited_mem (A : Finset ℝ) (n : ℕ) (S : Finset V) (z : V → ℝ)
    (hc : S.card ≤ n) (hz : ∀ i ∈ S, z i ∈ A) :
    (∏ i ∈ S, z i) ∈ limitedProducts A n := by
  induction n generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp (by omega : S.card = 0)]
    simp [limitedProducts]
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp [limitedProducts]
    rw [← Finset.mul_prod_erase S _ ha,limitedProducts]
    have ht := ih (S.erase a) (by have := Finset.card_erase_add_one ha;omega)
      (fun i hi => hz _ (Finset.mem_erase.mp hi).2)
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(z a,∏ x ∈ S.erase a, z x),Finset.mem_product.mpr ⟨hz a ha,ht⟩,rfl⟩)

noncomputable def edgeValues (n : ℕ) :=
  (((Finset.range (n+2)) ×ˢ (Finset.range (n+2))).image fun z => edgeVal 1 1 z.1 z.2)

theorem in_edgeValues {n a b : ℕ} (ha : a ≤ n+1) (hb : b ≤ n+1) :
    edgeVal 1 1 a b ∈ edgeValues n :=
  Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha),Finset.mem_range.mpr (Nat.lt_succ_of_le hb)⟩,rfl⟩

noncomputable def rowValues (n : ℕ) :=
  (((insert 1 (insert 2 (edgeValues n))) ×ˢ limitedProducts (edgeValues n) n).image
    fun z => z.1*z.2)

omit [DecidableEq V] [Fintype V] in
theorem row_in_values {n : ℕ} (L R U : Finset V) (i : V) (h : deg G L i ≤ n)
    (hU : U ⊆ L) (hd : ∀ j ∈ L, deg G R j ≤ n) :
    rowG G L R 1 1 U i ∈ rowValues n := by
  have ha : bonus 1 (deg G L i) ∈ insert 1 (insert 2 (edgeValues n)) := by
    unfold bonus
    split <;> norm_num
  exact Finset.mem_image.mpr ⟨(bonus 1 (deg G L i),∏ j ∈ nb G U i, edgeVal 1 1 (deg G L i) (deg G R j)),Finset.mem_product.mpr ⟨ha,
    limited_mem _ _ (nb G U i) (fun j => edgeVal 1 1 (deg G L i) (deg G R j)) ((deg_mono G hU i).trans h) fun j hj =>
      in_edgeValues (Nat.le_succ_of_le h)
        (Nat.le_succ_of_le (hd j (hU (nb_sub G U i hj))))⟩,rfl⟩

noncomputable def rowRatios (n : ℕ) :=
  ((rowValues n ×ˢ rowValues n).image fun z => z.1/z.2)

omit [Fintype V] in
theorem limited_cut {w : V} {n : ℕ} (ht : topLeft G L R w) (hn : deg G R w = n) :
    secondDrop G L R 1 1 w ∈ limitedProducts (rowRatios n) (n*n) := by
  let T := (nb G R w).biUnion (shadows G L w)
  have hd (i) (hi : i ∈ L) := (ht.2.2.1 i hi).trans_eq hn
  have hj (j) (hj : j ∈ R) := (ht.2.2.2 j hj).trans_eq hn
  have ht' : T ⊆ L.erase w := by
    intro i hi
    obtain ⟨j,_,ha⟩ := Finset.mem_biUnion.mp hi
    exact nb_sub G _ _ ha
  have he : (∏ i ∈ T, cutRatio G L R 1 1 w i) = secondDrop G L R 1 1 w := by
    apply Finset.prod_subset ht'
    intro i hi hi'
    have hx : nb G (nb G R w) i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj'
      obtain ⟨hy,hij⟩ := (nb_mem G).mp hj'
      exact hi' (Finset.mem_biUnion.mpr ⟨j,hy,(nb_mem G).mpr ⟨hi,hij.symm⟩⟩)
    rw [(cut_share_eq G one_pos one_pos ht (Finset.mem_erase.mp hi).2).mpr
      (Or.inr (by rw [deg,hx,Finset.card_empty])),groupShare,hx,Finset.prod_empty]
  have hc : T.card ≤ n*n := by
    apply (Finset.card_biUnion_le_card_mul (nb G R w) (shadows G L w) n (fun j hj' =>
      (deg_mono G (Finset.erase_subset w L) j).trans (hj j (nb_sub G R w hj')))).trans
    change deg G R w * n ≤ n*n
    rw [hn]
  rw [← he]
  apply limited_mem _ _ _ _ hc
  intro i hi
  have hi' := hd i (Finset.mem_erase.mp (ht' hi)).2
  let U := outsideR G R w
  have hs : U ⊆ R := Finset.sdiff_subset
  exact Finset.mem_image.mpr ⟨(rowG G U L 1 1 U i,rowG G R L 1 1 U i),Finset.mem_product.mpr
    ⟨row_in_values G U L U i ((deg_mono G hs i).trans hi') (Finset.Subset.refl _)
      (fun j hj' => hj j (hs hj')), row_in_values G R L U i hi' hs hj⟩,rfl⟩

omit [Fintype V] in
theorem limited_orig {w : V} {n : ℕ} (ht : topLeft G L R w) (hn : deg G R w = n) :
    orig G L R 1 1 w ∈ limitedProducts (rowValues n) n ∧
    firstDrop G L R 1 1 w ∈ limitedProducts (rowValues n) n := by
  have hs : L.erase w ⊆ L := Finset.erase_subset w L
  have hd (i) (hi : i ∈ L) := (ht.2.2.1 i hi).trans_eq hn
  have hj (j) (hj : j ∈ nb G R w) := (ht.2.2.2 j (nb_sub G R w hj)).trans_eq hn
  have hc (j) (hj' : j ∈ nb G R w) : (shadows G L w j).card ≤ n :=
    (deg_mono G hs j).trans (hj j hj')
  constructor
  · apply limited_mem _ _ _ _ hn.le
    intro j hj'
    let S := shadows G L w j
    have hc' := hc j hj'
    let a := edgeVal 1 1 ((S.card:ℝ)+1) (deg G R w)
    let f := fun i => edgeVal 1 1 ((S.card:ℝ)+1) (deg G R i)
    have ha : a ∈ edgeValues n := by
      unfold a
      rw [← Nat.cast_add_one]
      exact in_edgeValues (Nat.succ_le_succ hc') (Nat.le_succ_of_le hn.le)
    refine Finset.mem_image.mpr ⟨(a,∏ i ∈ S, f i),Finset.mem_product.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha),limited_mem _ _ S f hc' ?_⟩,rfl⟩
    intro i hi
    unfold f
    rw [← Nat.cast_add_one]
    exact in_edgeValues (Nat.succ_le_succ hc')
      (Nat.le_succ_of_le (hd i (hs (nb_sub G _ _ hi))))
  apply limited_mem _ _ _ _ hn.le
  intro j hj'
  exact row_in_values G (L.erase w) R (L.erase w) j (hc j hj') (Finset.Subset.refl _)
    (fun i hi => hd i (hs hi))

def claim_58 : Prop :=
  ∀ n : ℕ, ∃ M : Finset ℝ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V),
    G.Connected → (∃ L R, bigraph G L R ∧ L ∪ R = univ) →
    maximumAt G univ w → deg G univ w = n → reducedBoth G w ∈ M

theorem prove_claim_58 : claim_58 := by
  intro n
  let T := limitedProducts (rowValues n) n
  let U := limitedProducts (rowRatios n) (n*n)
  let M := (((T ×ˢ U) ×ˢ T).image (fun z => (z.1.1+z.1.2)/z.2))
  refine ⟨insert 1 M,?_⟩
  rintro V _ _ G w hc ⟨L,R,h,hu⟩ hm hd
  by_cases hx : 0 < deg G univ w
  · apply Finset.mem_insert_of_mem
    have ht (A B : Finset V) (he : bigraph G A B) (ha : A ∪ B = univ) (hw : w ∈ A) :
        reducedBoth G w ∈ M := by
      have hf : topLeft G A B w := top_left G he hw (ha.symm ▸ hm) (ha.symm ▸ hx)
      have hn : deg G B w = n := by
        rw [← hd,← ha,deg,deg,nb_left G he hw]
      rw [reducedBoth_eq G he ha hw hf.2.1]
      have h1 := limited_orig G hf hn
      exact Finset.mem_image.mpr ⟨((firstDrop G A B 1 1 w,secondDrop G A B 1 1 w),orig G A B 1 1 w),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1.2,limited_cut G hf hn⟩,h1.1⟩,rfl⟩
    rcases Finset.mem_union.mp (show w ∈ L ∪ R by rw [hu];exact Finset.mem_univ w) with hl|hr
    · exact ht L R h hu hl
    exact ht R L (bi_swap G h) ((Finset.union_comm _ _).trans hu) hr
  have he : (univ : Finset V) = {w} := by
    ext i
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    obtain ⟨f,_⟩ := hc.exists_walk_length_eq_dist w i
    cases f with
    | nil => rfl
    | cons e _ => exact (hx (deg_pos G (mem_univ _) e)).elim
  have hn : nb G {w} w = ∅ := by ext i;simp [nb_mem];aesop
  have hr : restV G {w} w = ∅ := by ext i;simp [rest_mem];aesop
  have hz : reducedBoth G w = 1 := by
    rw [reducedBoth,← ub_one,← ub_one,← ub_one,he,hr]
    norm_num [ub,isos,onEdges,bonus,deg,hn]
  exact Finset.mem_insert.mpr (Or.inl hz)

noncomputable def alphaG (S : Finset V) := (S.powerset.filter (stableIn G)).sup Finset.card

omit [DecidableEq V] [Fintype V] in
theorem alpha_attain (S : Finset V) :
    ∃ I, I ⊆ S ∧ stableIn G I ∧ I.card = alphaG G S := by
  have he : ∅ ∈ S.powerset.filter (stableIn G) := by simp [stableIn]
  obtain ⟨I,hi,ha⟩ := Finset.exists_mem_eq_sup _ ⟨_,he⟩ Finset.card
  exact ⟨I,Finset.mem_powerset.mp (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2,ha.symm⟩

omit [DecidableEq V] [Fintype V] in
theorem alpha_bound {S I : Finset V} (hi : I ⊆ S) (he : stableIn G I) : I.card ≤ alphaG G S :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hi,he⟩)

omit [DecidableEq V] [Fintype V] in
theorem leading_bounds (S : Finset V) (hp : 1 ≤ p) :
    p ^ alphaG G S ≤ indPoly G S p ∧ indPoly G S p ≤ (indep G S:ℝ)*p ^ alphaG G S := by
  rw [poly_expansion]
  obtain ⟨I,hI,he,hc⟩ := alpha_attain G S
  have hp' := zero_le_one.trans hp
  have hi : I ∈ S.powerset.filter (stableIn G) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI,he⟩
  constructor
  · rw [← hc]
    exact Finset.single_le_sum (f := fun a : Finset V => p^a.card) (fun _ _ => by positivity) hi
  rw [indep,← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun _ h => pow_le_pow_right₀ hp (Finset.le_sup h))

theorem compare_growth {a b C : ℝ} (hc : 0 ≤ C)
    (h : ∀ t : ℝ, 1 ≤ t → t^a ≤ C*t^b) : a ≤ b := by
  by_contra! ha
  have he : 0 < a-b := by linarith
  let t := (C+1)^((a-b)⁻¹)
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith) (by positivity)
  have ht' : 0 < t := by linarith
  have hu : t^(a-b) ≤ C := by
    rw [Real.rpow_sub ht',div_le_iff₀ (by positivity)]
    exact h t ht
  rw [show t^(a-b) = C+1 from Real.rpow_inv_rpow (by linarith) he.ne'] at hu
  linarith

noncomputable def caroG (S : Finset V) := ∑ i ∈ S, 1/((deg G S i:ℝ)+1)

def claim_59 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ p : ℝ, 0 < p → (∑ I ∈ univ.powerset.filter (stableIn G), p^I.card) ≥
      ∏ i, (((deg G univ i:ℝ)+1)*p+1)^(1/((deg G univ i:ℝ)+1))) ∧
    (alphaG G univ:ℝ) ≥ caroG G univ

theorem prove_claim_59 : claim_59 := by
  intro V _ _ G
  constructor
  · intro p hp
    rw [← poly_expansion]
    exact (lower_all G _ hp).1
  apply compare_growth (C := (indep G univ:ℝ)) (by positivity)
  intro t ht
  have ht' := one_pos.trans_le ht
  rw [caroG,Real.rpow_sum_of_pos ht',Real.rpow_natCast]
  refine le_trans ?_ ((lower_all G _ ht').1.trans (leading_bounds G _ ht).2)
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
    Real.rpow_le_rpow ht'.le (by nlinarith [Nat.cast_nonneg (α := ℝ) (deg G univ i)])
      (by positivity))

noncomputable def meanDeg (S : Finset V) := (∑ i ∈ S, (deg G S i:ℝ)) / S.card

def claim_60 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), 0 < Fintype.card V →
    (Fintype.card V:ℝ)/(meanDeg G univ+1) ≤ caroG G univ ∧
    (Fintype.card V:ℝ)/(meanDeg G univ+1) ≤ alphaG G univ

theorem prove_claim_60 : claim_60 := by
  intro V _ _ G hv
  have hx : 0 < (Fintype.card V:ℝ) := by exact_mod_cast hv
  have h := Finset.sq_sum_div_le_sum_sq_div (univ : Finset V) (fun _ => (1:ℝ))
    (g := fun i => (deg G univ i:ℝ)+1) (fun _ _ => by positivity)
  simp only [one_pow,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] at h
  have ht : (Fintype.card V:ℝ)/(meanDeg G univ+1) ≤ caroG G univ := by
    refine le_trans (le_of_eq ?_) h
    rw [meanDeg,Finset.card_univ,div_add_one hx.ne',div_div_eq_mul_div,sq]
  exact ⟨ht,ht.trans (prove_claim_59 V G).2⟩

def firstAmong (S : Finset V) (σ : Equiv.Perm V) (i : V) : Prop :=
  ∀ j ∈ S, Fintype.equivFin V (σ i) ≤ Fintype.equivFin V (σ j)

noncomputable def earliestSet (σ : Equiv.Perm V) :=
  univ.filter (fun i => firstAmong (closedN G univ i) σ i)

noncomputable def firstIndicator (S : Finset V) (σ : Equiv.Perm V) (i : V) : ℝ :=
  if firstAmong S σ i then 1 else 0

theorem first_chance (S : Finset V) (a : V) (ha : a ∈ S) :
    (∑ σ : Equiv.Perm V, firstIndicator S σ a)/(Fintype.card (Equiv.Perm V):ℝ) = 1/(S.card:ℝ) := by
  let r := Fintype.equivFin V
  have he (σ : Equiv.Perm V) : (∑ i ∈ S, firstIndicator S σ i) = 1 := by
    obtain ⟨i,hi,hm⟩ := Finset.exists_min_image S (fun i => r (σ i)) ⟨a,ha⟩
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact ite_eq_left hm
    intro j hj hji
    exact ite_eq_right (show ¬ firstAmong S σ j from fun h =>
      hji (σ.injective (r.injective (le_antisymm (h i hi) (hm j hj)))))
  have hs (i) (hi : i ∈ S) :
      (∑ σ : Equiv.Perm V, firstIndicator S σ i) = ∑ σ : Equiv.Perm V, firstIndicator S σ a := by
    have hm (j) (hj : j ∈ S) : Equiv.swap i a j ∈ S := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> assumption
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i a))
    intro σ
    have hv : firstAmong S σ i ↔ firstAmong S (σ * Equiv.swap i a) a := by
      simp only [firstAmong,Equiv.Perm.mul_apply,Equiv.swap_apply_right]
      refine ⟨fun h j hj => h _ (hm j hj),?_⟩
      intro h j hj
      simpa only [Equiv.swap_apply_self] using h _ (hm j hj)
    change firstIndicator S σ i = firstIndicator S (σ * Equiv.swap i a) a
    simp only [firstIndicator,hv]
  have hn := congrArg (fun f : Equiv.Perm V → ℝ => ∑ σ, f σ) (funext he)
  rw [Finset.sum_comm,Finset.sum_congr rfl hs] at hn
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one] at hn
  have h1 : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_,ha⟩
  have h2 : 0 < (Fintype.card (Equiv.Perm V):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_eq_div_iff h2.ne' h1.ne',one_mul,mul_comm]
  exact hn

def claim_61 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ σ : Equiv.Perm V, stableIn G (earliestSet G σ) ∧
      ∀ i, i ∈ earliestSet G σ ↔ ∀ j ∈ nb G univ i, earlier (σ i) (σ j)) ∧
    (∀ i, (∑ σ : Equiv.Perm V, if i ∈ earliestSet G σ then (1:ℝ) else 0) /
      Fintype.card (Equiv.Perm V) = 1/((deg G univ i:ℝ)+1)) ∧
    (∑ σ : Equiv.Perm V, ((earliestSet G σ).card:ℝ)) / Fintype.card (Equiv.Perm V) = caroG G univ

theorem prove_claim_61 : claim_61 := by
  intro V _ _ G
  have hf (σ : Equiv.Perm V) (i) : i ∈ earliestSet G σ ↔ firstAmong (closedN G univ i) σ i := by
    simp [earliestSet]
  have he (σ : Equiv.Perm V) (i) : i ∈ earliestSet G σ ↔ ∀ j ∈ nb G univ i, earlier (σ i) (σ j) := by
    rw [hf]
    constructor
    · intro h j hj
      exact lt_of_le_of_ne (h j ((closed_mem G).mpr (.inr ((nb_mem G).mp hj)))) (fun e =>
        ((nb_mem G).mp hj).2.ne (σ.injective ((Fintype.equivFin V).injective e)))
    intro h j hj
    rcases (closed_mem G).mp hj with rfl|hj
    · exact le_rfl
    exact (h j ((nb_mem G).mpr hj)).le
  have hh (i) : (∑ σ : Equiv.Perm V, if i ∈ earliestSet G σ then (1:ℝ) else 0) /
      Fintype.card (Equiv.Perm V) = 1/((deg G univ i:ℝ)+1) := by
    have hm := first_chance (closedN G univ i) i ((closed_mem G).mpr (Or.inl rfl))
    simpa only [hf,firstIndicator,closed_card,Nat.cast_add,Nat.cast_one] using hm
  refine ⟨fun σ => ⟨?_,he σ⟩,hh,?_⟩
  · intro i hi j hj hij
    exact lt_asymm ((he σ i).mp hi j ((nb_mem G).mpr ⟨mem_univ _,hij⟩))
      ((he σ j).mp hj i ((nb_mem G).mpr ⟨mem_univ _,hij.symm⟩))
  have hc (σ : Equiv.Perm V) : ((earliestSet G σ).card:ℝ) =
      ∑ i, if i ∈ earliestSet G σ then 1 else 0 := by
    rw [Finset.sum_boole]
    simp
  simp only [hc]
  rw [Finset.sum_comm,Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => hh i)

noncomputable def sumEdges (S : Finset V) (z : V → V → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ (nb G S i).filter (earlier i), z i j

omit [DecidableEq V] [Fintype V] in
theorem swap_sums (L R : Finset V) (g : V → V → ℝ) :
    (∑ j ∈ R, ∑ i ∈ nb G L j, g i j) = ∑ i ∈ L, ∑ j ∈ nb G R i, g i j := by
  simp only [nb,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.adj_comm]

omit [DecidableEq V] in
theorem split_edges (S : Finset V) (g : V → V → ℝ) :
    sumEdges G S (fun i j => g i j + g j i) = ∑ i ∈ S, ∑ j ∈ nb G S i, g i j := by
  have h : sumEdges G S (fun i j => g j i) =
      ∑ i ∈ S, ∑ j ∈ (nb G S i).filter (fun j => ¬ earlier i j), g i j := by
    simp only [sumEdges,Finset.sum_filter]
    rw [swap_sums G S S (fun j i => if earlier i j then g j i else 0)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    simp only [earlier_rev G ((nb_mem G).mp hj).2]
  have he : sumEdges G S (fun i j => g i j + g j i) =
      sumEdges G S g + sumEdges G S (fun i j => g j i) := by
    simp only [sumEdges,Finset.sum_add_distrib]
  rw [he,h,sumEdges,← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => Finset.sum_filter_add_sum_filter_not _ (earlier i) (g i)

noncomputable def edgeInd (S : Finset V) (i j : V) :=
  1/((min (deg G S i) (deg G S j):ℕ):ℝ)

noncomputable def incidentPay (I : Finset V) (i : V) :=
  if i ∈ I then 1/(deg G univ i:ℝ) else 0

def claim_62 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (I : Finset V),
    stableIn G I →
    let z := incidentPay G I
    let B := univ.filter (fun i => deg G univ i = 0)
    (∀ i j, G.Adj i j → z i + z j ≤ edgeInd G univ i j) ∧
    (I.card:ℝ) = ((I ∩ B).card:ℝ) + sumEdges G univ (fun i j => z i+z j) ∧
    (I.card:ℝ) ≤ sumEdges G univ (edgeInd G univ) + isoNum G univ

theorem prove_claim_62 : claim_62 := by
  intro V _ _ G I hi z B
  have he (i j) (h : G.Adj i j) : z i + z j ≤ edgeInd G univ i j := by
    have hx := deg_pos G (mem_univ j) h
    have hy := deg_pos G (mem_univ i) h.symm
    have hp : (0:ℝ) < min (deg G univ i:ℝ) (deg G univ j:ℝ) :=
      lt_min (by exact_mod_cast hx) (by exact_mod_cast hy)
    rw [edgeInd,Nat.cast_min]
    unfold z incidentPay
    by_cases h1 : i ∈ I
    · rw [ite_eq_left h1,ite_eq_right (fun h2 => hi i h1 j h2 h),add_zero]
      exact div_le_div_of_nonneg_left zero_le_one hp (min_le_left _ _)
    rw [ite_eq_right h1,zero_add]
    by_cases h2 : j ∈ I
    · rw [ite_eq_left h2]
      exact div_le_div_of_nonneg_left zero_le_one hp (min_le_right _ _)
    rw [ite_eq_right h2]
    exact div_nonneg zero_le_one hp.le
  have hw (i : V) : (∑ _j ∈ nb G univ i, z i) = if i ∈ I \ B then (1:ℝ) else 0 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    by_cases hd : deg G univ i = 0
    · have hh : (nb G univ i).card = 0 := hd
      simp [B,hd,hh]
    have h1 : (deg G univ i:ℝ) ≠ 0 := by exact_mod_cast hd
    change (deg G univ i:ℝ) * z i = _
    by_cases ha : i ∈ I <;> simp [B,z,incidentPay,hd,h1,ha]
  have ha : (I.card:ℝ) = ((I ∩ B).card:ℝ) + sumEdges G univ (fun i j => z i + z j) := by
    rw [split_edges G univ (fun i _ => z i)]
    simp only [hw]
    rw [Finset.sum_boole]
    have hz : univ.filter (fun i => i ∈ I \ B) = I \ B := by ext;simp
    rw [hz,← Nat.cast_add,add_comm,Finset.card_sdiff_add_card_inter]
  refine ⟨he,ha,?_⟩
  rw [ha,add_comm]
  refine add_le_add (sum_le_sum fun i _ => sum_le_sum fun j hj =>
    he i j ((nb_mem G).mp (Finset.mem_filter.mp hj).1).2) ?_
  exact_mod_cast (Finset.card_le_card (show I ∩ B ⊆ B from Finset.inter_subset_right))

noncomputable def edgeGrowth (a b : ℕ) := ((2:ℝ)^a+2^b)^(1/((a:ℝ)*b))

theorem edge_growth_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : 1 ≤ p) :
    edgeVal p p b a ≤ edgeGrowth a b * p^(1/((min a b:ℕ):ℝ)) := by
  have hp := one_pos.trans_le ht
  have h (d : ℕ) (hd : d ≤ max a b) :
      (1+p)^d ≤ (2:ℝ)^d*p^(max a b) := by
    calc
      _ ≤ (2*p)^d := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by rw [mul_pow];exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hd) (by positivity)
  have he : mix p p b a ≤ ((2:ℝ)^a+2^b)*p^(max a b) := by
    rw [mix,Real.rpow_natCast,Real.rpow_natCast,add_mul]
    linarith [h a (le_max_left _ _),h b (le_max_right _ _)]
  have hx : 0 ≤ mix p p b a := by
    rw [mix,Real.rpow_natCast,Real.rpow_natCast]
    linarith [one_le_pow₀ (show 1 ≤ 1+p by linarith) (n := a),
      one_le_pow₀ (show 1 ≤ 1+p by linarith) (n := b)]
  have hm : (max a b:ℝ)*(1/((a:ℝ)*b)) = 1/((min a b:ℕ):ℝ) := by
    rw [Nat.cast_min]
    rcases le_total (a:ℝ) b with h1|h1
    · rw [min_eq_left h1,max_eq_right h1]
      field_simp
    rw [min_eq_right h1,max_eq_left h1]
    field_simp
  unfold edgeVal edgeGrowth
  refine (Real.rpow_le_rpow hx he (show 0 ≤ 1/((a:ℝ)*b) by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast p,← Real.rpow_mul hp.le,
    Nat.cast_max,hm]

noncomputable def growthConst (S : Finset V) :=
  (2:ℝ)^isoNum G S * onEdges G S (fun i j => edgeGrowth (deg G S i) (deg G S j))

omit [DecidableEq V] in
theorem upper_growth (S : Finset V) (ht : 1 ≤ p) :
    ub G S p ≤ growthConst G S * p^(sumEdges G S (edgeInd G S) + isoNum G S) := by
  have hp := one_pos.trans_le ht
  let v := fun i j => edgeGrowth (deg G S i) (deg G S j)
  have he : onEdges G S (pairVal G S p) ≤
      onEdges G S v * p^sumEdges G S (edgeInd G S) := by
    unfold sumEdges onEdges
    simp only [Real.rpow_sum_of_pos hp,← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ =>
      (edgeVal_pos hp.le hp.le (by positivity) (by positivity)).le) ?_
    intro i hi
    refine Finset.prod_le_prod₀ (fun _ _ => (edgeVal_pos hp.le hp.le (by positivity) (by positivity)).le) ?_
    intro j hj
    obtain ⟨hj',hij⟩ := (nb_mem G).mp (Finset.mem_filter.mp hj).1
    exact edge_growth_bound (deg_pos G hj' hij) (deg_pos G hi hij.symm) ht
  have h0 : 0 ≤ onEdges G S (pairVal G S p) :=
    Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ =>
      (edgeVal_pos hp.le hp.le (by positivity) (by positivity)).le)
  have ht' : (1+p)^isoNum G S ≤ (2:ℝ)^isoNum G S*p^isoNum G S := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [ub,isos_exp,growthConst,Real.rpow_add hp,Real.rpow_natCast]
  exact (mul_le_mul ht' he h0 (by positivity)).trans_eq (by unfold v;ring)

def claim_63 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ p : ℝ, 0 < p → (∑ I ∈ univ.powerset.filter (stableIn G), p^I.card) ≤
      (1+p)^isoNum G univ * upperFormula G univ p) ∧
    (alphaG G univ:ℝ) ≤ sumEdges G univ (edgeInd G univ) + isoNum G univ

theorem prove_claim_63 : claim_63 := by
  intro V _ _ G
  constructor
  · intro p hp
    rw [← poly_expansion]
    exact (prove_claim_44 V G).2.2 p hp
  have hc : 0 ≤ growthConst G univ := by
    unfold growthConst onEdges edgeGrowth
    exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ =>
      Finset.prod_nonneg (fun _ _ => by positivity)))
  apply compare_growth hc
  intro t ht
  rw [Real.rpow_natCast]
  exact (leading_bounds G univ ht).1.trans
    ((ub_global G (one_pos.trans_le ht)).1.trans (upper_growth G univ ht))

abbrev Degrees := ℕ →₀ ℚ

def nonnegLaw (ρ : Degrees) : Prop := ∀ d, 0 ≤ ρ d

def probLaw (ρ : Degrees) : Prop := nonnegLaw ρ ∧ (∑ d ∈ ρ.support, ρ d) = 1

def matchesLaw (ρ : Degrees) : Prop :=
  0 < Fintype.card V ∧ ∀ d : ℕ, ((univ.filter (fun i => deg G univ i = d)).card:ℝ) =
    (Fintype.card V:ℝ)*(ρ d:ℝ)

noncomputable def vertexSum (f : ℕ → ℝ) := ∑ i, f (deg G univ i)
noncomputable def lawSum (ρ : Degrees) (f : ℕ → ℝ) := ∑ d ∈ ρ.support, (ρ d:ℝ)*f d

noncomputable def normPoly (p : ℝ) := indPoly G univ p ^ (1/(Fintype.card V:ℝ))

def valuesLaw (ρ : Degrees) (p : ℝ) : Set ℝ :=
  {t | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
    matchesLaw G ρ ∧ normPoly G p = t}

noncomputable def smallValue (ρ : Degrees) (p : ℝ) :=
  ∏ d ∈ ρ.support, indPoly (cliqueG (d+1)) univ p ^ ((ρ d:ℝ) / ((d:ℝ)+1))

theorem law_mass (ρ : Degrees) (h : probLaw ρ) : lawSum ρ (fun _ => 1) = 1 := by
  simp only [lawSum,mul_one]
  exact_mod_cast h.2

omit [DecidableEq V] in
theorem law_of_sums {ρ : Degrees} (h : probLaw ρ) {n : ℕ} (hn : 0 < n)
    (ha : ∀ f, vertexSum G f = (n:ℝ)*lawSum ρ f) :
    Fintype.card V = n ∧ matchesLaw G ρ := by
  have hc := ha (fun _ => 1)
  rw [law_mass ρ h] at hc
  simp [vertexSum] at hc
  refine ⟨hc,hc.symm ▸ hn,fun d => ?_⟩
  have he := ha (fun i => if i = d then 1 else 0)
  simp only [vertexSum,Finset.sum_boole,lawSum,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finsupp.mem_support_iff] at he
  rw [he,hc]
  by_cases hz : ρ d = 0 <;> simp [hz]

omit [DecidableEq V] in
theorem law_sums {ρ : Degrees} (h : matchesLaw G ρ) (f : ℕ → ℝ) :
    vertexSum G f = (Fintype.card V:ℝ)*lawSum ρ f := by
  have hm (i : V) (_hi : i ∈ univ) : deg G univ i ∈ ρ.support := by
    rw [Finsupp.mem_support_iff]
    intro he
    have hh := h.2 (deg G univ i)
    rw [he,Rat.cast_zero,mul_zero,Nat.cast_eq_zero] at hh
    exact (Finset.card_ne_zero.mpr (show (univ.filter (fun j => deg G univ j = deg G univ i)).Nonempty from
      ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)) hh
  rw [vertexSum,← Finset.sum_fiberwise_of_maps_to hm,lawSum,Finset.mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Finset.sum_congr rfl (show ∀ i ∈ univ.filter (fun i => deg G univ i = d),
      f (deg G univ i) = f d from fun i hi => congrArg f (Finset.mem_filter.mp hi).2),
    Finset.sum_const,nsmul_eq_mul,h.2,mul_assoc]

theorem denominator_scale {I : Type} [Fintype I] (z : I → ℚ) (hz : ∀ i, 0 ≤ z i) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : I → ℕ, ∀ i, (c i:ℚ) = n*z i := by
  let n := ∏ i, (z i).den
  have hn : 0 < n := Finset.prod_pos (fun i _ => (z i).den_pos)
  have hx (i : I) : ∃ c : ℕ, (c:ℚ) = n*z i := by
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun j => (z j).den) (Finset.mem_univ i)
    have he : n = (z i).den * k := hk
    refine ⟨k*(z i).num.toNat,?_⟩
    have hd : ((z i).den:ℚ) ≠ 0 := by exact_mod_cast (z i).den_pos.ne'
    have ht : ((z i).num.toNat:ℚ) = ((z i).num:ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hz i))
    rw [he,Nat.cast_mul,Nat.cast_mul,ht]
    conv_rhs => rhs;rw [← Rat.num_div_den (z i)]
    field_simp
  choose c hc using hx
  exact ⟨n,hn,c,hc⟩

abbrev CliquePts (I : Type) (d c : I → ℕ) := Σ i, Fin (c i) × Fin (d i + 1)

def cliqueLayout {I : Type} (d c : I → ℕ) : SimpleGraph (CliquePts I d c) :=
  SimpleGraph.fromRel (fun x y => x.1 = y.1 ∧ x.2.1.val = y.2.1.val)

theorem clique_layout_closed {I : Type} [Fintype I] [DecidableEq I] (d c : I → ℕ) (u v : CliquePts I d c) :
    v ∈ closedN (cliqueLayout d c) univ u ↔ u.1 = v.1 ∧ u.2.1.val = v.2.1.val := by
  rw [closed_mem,cliqueLayout,SimpleGraph.fromRel_adj]
  simp only [Finset.mem_univ,true_and]
  by_cases h : v = u
  · subst v;simp
  simp only [h,false_or]
  exact ⟨fun e => e.2.elim id (fun a => ⟨a.1.symm,a.2.symm⟩),fun e => ⟨Ne.symm h,Or.inl e⟩⟩

theorem clique_layout_cluster {I : Type} [Fintype I] [DecidableEq I] (d c : I → ℕ) :
    cluster (cliqueLayout d c) univ := by
  intro a _ b _ hab
  have hc := (clique_layout_closed d c a b).mp ((closed_mem _).mpr (.inr ⟨mem_univ _,hab⟩))
  ext x
  rw [clique_layout_closed,clique_layout_closed]
  exact ⟨fun e => ⟨hc.1.symm.trans e.1,hc.2.symm.trans e.2⟩,fun e => ⟨hc.1.trans e.1,hc.2.trans e.2⟩⟩

theorem clique_layout_degree {I : Type} [Fintype I] [DecidableEq I] (d c : I → ℕ) (u : CliquePts I d c) :
    deg (cliqueLayout d c) univ u = d u.1 := by
  obtain ⟨i,a,b⟩ := u
  let f : Fin (d i + 1) ↪ CliquePts I d c :=
    ⟨fun t => ⟨i,a,t⟩,fun x y h => (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2⟩
  have he : closedN (cliqueLayout d c) univ ⟨i,a,b⟩ = univ.map f := by
    ext ⟨j,s,t⟩
    rw [clique_layout_closed,Finset.mem_map]
    constructor
    · rintro ⟨rfl,hs⟩
      have : a = s := Fin.ext hs
      subst s
      exact ⟨t,mem_univ _,rfl⟩
    rintro ⟨k,_,hk⟩
    change (⟨i,a,k⟩ : CliquePts I d c) = ⟨j,s,t⟩ at hk
    have h1 := congrArg Sigma.fst hk
    have h2 := congrArg (fun z : CliquePts I d c => z.2.1.val) hk
    exact ⟨h1,h2⟩
  have hh := congrArg Finset.card he
  rw [closed_card,Finset.card_map,Finset.card_univ,Fintype.card_fin] at hh
  exact Nat.succ.inj hh

theorem clique_layout_sum {I : Type} [Fintype I] [DecidableEq I] (d c : I → ℕ) (f : ℕ → ℝ) :
    vertexSum (cliqueLayout d c) f = ∑ i, (c i:ℝ)*((d i:ℝ)+1)*f (d i) := by
  rw [vertexSum,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [clique_layout_degree,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

theorem realize_cliques (ρ : Degrees) (h : probLaw ρ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U),
      matchesLaw H ρ ∧ cluster H univ := by
  let d : ρ.support → ℕ := fun i => i.val
  let z : ρ.support → ℚ := fun i => ρ i.val / ((i.val:ℚ)+1)
  obtain ⟨n,hn,c,hc⟩ := denominator_scale z (fun i => div_nonneg (h.1 _) (by positivity))
  refine ⟨CliquePts ρ.support d c,inferInstance,inferInstance,cliqueLayout d c,?_,clique_layout_cluster d c⟩
  refine (law_of_sums (cliqueLayout d c) h hn (fun f => ?_)).2
  rw [clique_layout_sum,lawSum,← Finset.sum_coe_sort ρ.support (fun j => (ρ j:ℝ)*f j),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (c i:ℝ) = (n:ℝ)*((ρ i.val:ℝ)/((i.val:ℝ)+1)) := by
    have ht := congrArg (fun q : ℚ => (q:ℝ)) (hc i)
    simpa [z] using ht
  rw [he]
  unfold d
  field_simp

omit [DecidableEq V] in
theorem poly_positive (hp : 0 ≤ p) :
    0 < indPoly G univ p := part_pos G _ _ (fun _ _ => hp)

omit [DecidableEq V] in
theorem norm_positive (hp : 0 ≤ p) :
    0 < normPoly G p := Real.rpow_pos_of_pos (poly_positive G hp) _

omit [DecidableEq V] in
theorem log_normal (hp : 0 ≤ p) : log (normPoly G p) =
    log (indPoly G univ p)/(Fintype.card V:ℝ) := by
  rw [normPoly,Real.log_rpow (poly_positive G hp)]
  ring

omit [DecidableEq V] in
theorem small_identity {ρ : Degrees} (h : matchesLaw G ρ) (hp : 0 < p) :
    low G univ p ^ (1/(Fintype.card V:ℝ)) = smallValue ρ p := by
  let f := fun d : ℕ => log (rootL p ((d:ℝ)+1))
  have ha (i : V) := rootL_pos hp (show 0 < (deg G univ i:ℝ)+1 by positivity)
  have hb (d : ℕ) : 0 < indPoly (cliqueG (d+1)) univ p := poly_positive _ hp.le
  have hx : 0 < low G univ p := prod_pos fun i _ => ha i
  have hy : 0 < smallValue ρ p := prod_pos (fun d _ => Real.rpow_pos_of_pos (hb d) _)
  apply (Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hx _))
    (Set.mem_Ioi.mpr hy)).mp
  have hc : 0 < (Fintype.card V:ℝ) := by exact_mod_cast h.1
  have hs : log (low G univ p) = vertexSum G f :=
    Real.log_prod (fun i _ => (ha i).ne')
  rw [Real.log_rpow hx,hs,law_sums G h,← mul_assoc,one_div,inv_mul_cancel₀ hc.ne',one_mul,
    lawSum,smallValue,Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hb i) _).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f rootL
  rw [Real.log_rpow (hb i),clique_value hp,Real.log_rpow (by positivity)]
  ring

theorem small_optimal {ρ : Degrees} (h : matchesLaw G ρ) (hp : 0 < p) :
    smallValue ρ p ≤ normPoly G p ∧
    (normPoly G p = smallValue ρ p ↔ cliqueDecomp G univ (fun _ => True)) := by
  have hc : 0 < (Fintype.card V:ℝ) := by exact_mod_cast h.1
  have hx : 0 < low G univ p := prod_pos fun _ _ => rootL_pos hp (by positivity)
  rw [← small_identity G h hp,normPoly,cluster_iff]
  refine ⟨Real.rpow_le_rpow hx.le (lower_all G _ hp).1 (by positivity),?_,?_⟩
  · intro eq
    have hh := congrArg (fun t : ℝ => t ^ (Fintype.card V:ℝ)) eq
    rw [one_div,Real.rpow_inv_rpow (poly_positive G hp.le).le hc.ne',Real.rpow_inv_rpow hx.le hc.ne'] at hh
    exact ⟨(lower_all G _ hp).2.mp hh,fun _ _ => trivial⟩
  intro he
  rw [(lower_all G _ hp).2.mpr he.1]

def claim_64 : Prop :=
  ∀ (ρ : Degrees) (p : ℝ), probLaw ρ → 0 < p →
    IsLeast (valuesLaw ρ p) (smallValue ρ p) ∧
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
      matchesLaw H ρ ∧ cliqueDecomp H univ (fun _ => True) ∧ normPoly H p = smallValue ρ p) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), matchesLaw G ρ →
    smallValue ρ p ≤ normPoly G p ∧
    (normPoly G p = smallValue ρ p ↔ cliqueDecomp G univ (fun _ => True))

theorem prove_claim_64 : claim_64 := by
  intro ρ p h hp
  obtain ⟨U,uf,ud,H,hH,hh⟩ := realize_cliques ρ h
  have hc := (cluster_iff H univ (fun _ => True)).mpr ⟨hh,fun _ _ => trivial⟩
  have he := (small_optimal H hH hp).2.mpr hc
  refine ⟨⟨⟨U,uf,ud,H,hH,he⟩,?_⟩,⟨U,uf,ud,H,hH,hc,he⟩,fun _ _ _ G hm => small_optimal G hm hp⟩
  rintro _ ⟨V,_,_,G,hg,rfl⟩
  exact (small_optimal G hg hp).1

def extremes (ρ : Degrees) (a b : ℕ) : Prop :=
  a ∈ ρ.support.erase 0 ∧ b ∈ ρ.support.erase 0 ∧ ∀ i ∈ ρ.support.erase 0, a ≤ i ∧ i ≤ b

noncomputable def takeSmall (ρ : Degrees) (a b : ℕ) :=
  ρ - Finsupp.single a (ρ a) - Finsupp.single b ((a:ℚ)/b * ρ a)

noncomputable def takeLarge (ρ : Degrees) (a b : ℕ) :=
  ρ - Finsupp.single a ((b:ℚ)/a * ρ b) - Finsupp.single b (ρ b)

def recMax (p : ℝ) (F : Degrees → ℝ) : Prop :=
  ∀ ρ : Degrees, nonnegLaw ρ →
    (ρ.support.erase 0 = ∅ → F ρ = (2:ℝ)^(ρ 0:ℝ)) ∧
    ∀ a b, extremes ρ a b →
      ((a:ℚ)*ρ a ≤ (b:ℚ)*ρ b →
        F ρ = indPoly (completeK a b) univ p ^ ((ρ a:ℝ)/b) * F (takeSmall ρ a b)) ∧
      ((b:ℚ)*ρ b ≤ (a:ℚ)*ρ a →
        F ρ = indPoly (completeK a b) univ p ^ ((ρ b:ℝ)/a) * F (takeLarge ρ a b))

def claim_65 : Prop :=
  ∀ p : ℝ, 0 < p → ∃ F : Degrees → ℝ, recMax p F ∧
    ∀ ρ, probLaw ρ → IsGreatest (valuesLaw ρ p) (F ρ)

theorem point_prob (d : ℕ) : probLaw (Finsupp.single d 1) := by
  constructor
  · intro i
    rw [Finsupp.single_apply]
    split <;> norm_num
  simp

theorem refute_claim_65 : ¬ claim_65 := by
  intro h
  obtain ⟨F,hr,hg⟩ := h 2 (by norm_num)
  let ρ : Degrees := Finsupp.single 0 1
  have hx : F ρ = 2 := by
    rw [(hr ρ (point_prob 0).1).1 (by simp [ρ])]
    norm_num [ρ]
  have hm := hg ρ (point_prob 0)
  have hh := hm.2 (prove_claim_64 ρ 2 (point_prob 0) (by norm_num)).1.1
  rw [hx,smallValue] at hh
  norm_num [ρ,Finsupp.support_single _ (by decide : (1:ℚ) ≠ 0),clique_value (by norm_num : (0:ℝ) < 2)] at hh

def peel (ρ τ : Degrees) : Prop :=
  ∃ a b, extremes ρ a b ∧
    (((a:ℚ)*ρ a ≤ (b:ℚ)*ρ b ∧ τ = takeSmall ρ a b) ∨
      ((b:ℚ)*ρ b ≤ (a:ℚ)*ρ a ∧ τ = takeLarge ρ a b))

def recStop (ρ : Degrees) : Prop :=
  ∃ τ, Relation.ReflTransGen (fun s t => nonnegLaw s ∧ peel s t ∧ nonnegLaw t) ρ τ ∧
    τ.support.erase 0 = ∅

def claim_66 : Prop :=
  ∀ ρ : Degrees, nonnegLaw ρ →
    recStop ρ ∧ ∀ τ, peel ρ τ → τ.support ⊂ ρ.support

theorem singleton_peel {t : ℚ} (ht : t ≠ 0) (τ : Degrees) :
    peel (Finsupp.single 1 t) τ ↔ τ = -Finsupp.single 1 t := by
  have he (a b : ℕ) : extremes (Finsupp.single 1 t) a b ↔ a = 1 ∧ b = 1 := by
    simp [extremes,Finsupp.support_single _ ht]
    omega
  simp [peel,he,takeSmall,takeLarge]
  have hm : (Finsupp.single 1 1 : Degrees) * Finsupp.single 1 t = Finsupp.single 1 t := by
    ext i
    simp only [Finsupp.mul_apply,Finsupp.single_apply]
    split <;> ring
  rw [hm]

theorem singleton_stop : ¬ recStop (Finsupp.single 1 1) := by
  rintro ⟨τ,h,hτ⟩
  rcases Relation.ReflTransGen.cases_head h with h'|⟨s,hs,_⟩
  · subst τ
    simp at hτ
  have he := (singleton_peel one_ne_zero s).mp hs.2.1
  have hn := hs.2.2 1
  rw [he,Finsupp.neg_apply,Finsupp.single_eq_same] at hn
  norm_num at hn

theorem singleton_no_shrink : ¬ (∀ τ, peel (Finsupp.single 1 1) τ →
    τ.support ⊂ (Finsupp.single 1 (1:ℚ) : Degrees).support) := by
  intro h
  have he := h _ ((singleton_peel one_ne_zero _).mpr rfl)
  rw [Finsupp.support_neg,Finset.ssubset_def] at he
  exact he.2 he.1

theorem refute_claim_66 : ¬ claim_66 := by
  intro h
  exact singleton_stop (h _ (point_prob 1).1).1

theorem peel_distinct {ρ : Degrees} (hr : nonnegLaw ρ) {a b : ℕ} (ha : a ∈ ρ.support.erase 0)
    (hb : b ∈ ρ.support.erase 0) (hne : a ≠ b) (hm : (a:ℚ)*ρ a ≤ (b:ℚ)*ρ b) :
    nonnegLaw (takeSmall ρ a b) ∧ (takeSmall ρ a b).support ⊂ ρ.support := by
  have hx := (Finset.mem_erase.mp ha).2
  have hy := (Finset.mem_erase.mp hb).2
  have hbp : 0 < (b:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1
  have hs (i : ℕ) (hi : a ≠ i) (hj : b ≠ i) : takeSmall ρ a b i = ρ i := by
    simp [takeSmall,hi,hj]
  have hz : takeSmall ρ a b a = 0 := by simp [takeSmall,Ne.symm hne]
  refine ⟨?_,Finset.ssubset_def.mpr ⟨?_,fun h => (Finsupp.mem_support_iff.mp (h hx)) hz⟩⟩
  · intro i
    by_cases hi : a = i
    · rw [← hi,hz]
    by_cases hj : b = i
    · rw [← hj]
      simp only [takeSmall,Finsupp.sub_apply,Finsupp.single_apply,hne,ite_false,sub_zero,ite_true]
      rw [sub_nonneg,div_mul_eq_mul_div,div_le_iff₀ hbp,mul_comm (ρ b)]
      exact hm
    rw [hs i hi hj]
    exact hr i
  intro i hi
  by_cases h1 : a = i
  · exact h1 ▸ hx
  by_cases h2 : b = i
  · exact h2 ▸ hy
  rw [Finsupp.mem_support_iff,hs i h1 h2] at hi
  exact Finsupp.mem_support_iff.mpr hi

theorem peel_distinct_rev {ρ : Degrees} (hr : nonnegLaw ρ) {a b : ℕ} (ha : a ∈ ρ.support.erase 0)
    (hb : b ∈ ρ.support.erase 0) (hne : a ≠ b) (hm : (b:ℚ)*ρ b ≤ (a:ℚ)*ρ a) :
    nonnegLaw (takeLarge ρ a b) ∧ (takeLarge ρ a b).support ⊂ ρ.support := by
  rw [show takeLarge ρ a b = takeSmall ρ b a from sub_right_comm _ _ _]
  exact peel_distinct hr hb ha (Ne.symm hne) hm

noncomputable def logEdge (p : ℝ) (a b : ℕ) := log (edgeVal p p a b)

theorem logEdge_comm (p : ℝ) (a b : ℕ) : logEdge p a b = logEdge p b a :=
  congrArg Real.log (edge_symm p p a b)

theorem logEdge_shift {a b c d : ℕ} (hp : 0 ≤ p)
    (ha : 0 < a) (hb : a ≤ b) (hc : 0 < c) (hd : c ≤ d) :
    logEdge p a c + logEdge p b d ≤ logEdge p a d + logEdge p b c := by
  have h1 : 0 < (a:ℝ) := by exact_mod_cast ha
  have h2 : 0 < (c:ℝ) := by exact_mod_cast hc
  have h3 : 0 < (d:ℝ) := by exact_mod_cast hc.trans_le hd
  have h : edgeVal p p c a / edgeVal p p c b ≤ edgeVal p p d a / edgeVal p p d b :=
    (prove_claim_17 a b p p h1 (by exact_mod_cast hb) hp hp) (show (c:ℝ) ∈ Set.Ioi 0 from h2)
      (show (d:ℝ) ∈ Set.Ioi 0 from h3) (by exact_mod_cast hd)
  have he (i j : ℕ) := edgeVal_pos hp hp (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) j)
  have hh := Real.log_le_log (div_pos (he c a) (he c b)) h
  rw [Real.log_div (he c a).ne' (he c b).ne',Real.log_div (he d a).ne' (he d b).ne'] at hh
  rw [logEdge_comm p a c,logEdge_comm p b d,logEdge_comm p a d,logEdge_comm p b c]
  unfold logEdge
  linarith

theorem logK_prod (hp : 0 ≤ p) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    log (indPoly (completeK a b) univ p) = a*b*logEdge p a b := by
  have he : mix p p a b = indPoly (completeK a b) univ p := by
    rw [mix,Real.rpow_natCast,Real.rpow_natCast,complete_eq,add_comm]
  rw [logEdge,edgeVal,he,Real.log_rpow (poly_positive _ hp)]
  field_simp

def blockCount (a b t : ℕ) := (if t=a then b else 0) + (if t=b then a else 0)

def claim_67 : Prop :=
  ∀ (a b c d : ℕ) (p : ℝ), a < b → c < d → 0 < p →
    indPoly (completeK a c) univ p ^ (b*d) * indPoly (completeK b d) univ p ^ (a*c) ≤
    indPoly (completeK a d) univ p ^ (b*c) * indPoly (completeK b c) univ p ^ (a*d) ∧
    ∀ t, b*d*blockCount a c t + a*c*blockCount b d t =
      b*c*blockCount a d t + a*d*blockCount b c t

theorem prove_claim_67 : claim_67 := by
  intro a b c d p hab hcd hp
  constructor
  · by_cases h : a = 0
    · subst a
      simp only [complete_eq,pow_zero,zero_mul,add_sub_cancel_left,mul_one]
      rw [← pow_mul,← pow_mul,show c*(b*d) = d*(b*c) by ring]
    by_cases h' : c = 0
    · subst c
      simp only [complete_eq,pow_zero,mul_zero,add_sub_cancel_right,mul_one,one_mul]
      rw [← pow_mul,← pow_mul,show a*(b*d) = b*(a*d) by ring]
    have ha := Nat.pos_of_ne_zero h
    have hc := Nat.pos_of_ne_zero h'
    have hb := ha.trans hab
    have hd := hc.trans hcd
    have hu (i j r : ℕ) := pow_pos (poly_positive (completeK i j) hp.le) r
    apply (Real.log_le_log_iff (mul_pos (hu _ _ _) (hu _ _ _)) (mul_pos (hu _ _ _) (hu _ _ _))).mp
    rw [Real.log_mul (hu _ _ _).ne' (hu _ _ _).ne',Real.log_mul (hu _ _ _).ne' (hu _ _ _).ne']
    simp only [Real.log_pow,Nat.cast_mul,logK_prod hp.le ha hc,logK_prod hp.le hb hd,
      logK_prod hp.le ha hd,logK_prod hp.le hb hc]
    have hh := mul_le_mul_of_nonneg_left (logEdge_shift hp.le ha hab.le hc hcd.le)
      (show 0 ≤ (a:ℝ)*b*c*d by positivity)
    linarith
  intro t
  unfold blockCount
  split_ifs <;> ring

variable {I J : Type}

def greedy (a : I → ℕ) (σ : Equiv.Perm I) : Prop :=
  ∀ i j, a i < a j → a (σ j) ≤ a (σ i)

def uncross [DecidableEq I] (a : I → ℕ) (σ τ : Equiv.Perm I) : Prop :=
  ∃ i j, a i < a j ∧ a (σ i) < a (σ j) ∧ τ = σ * Equiv.swap i j

def potential [Fintype I] (a : I → ℕ) (σ : Equiv.Perm I) := ∑ i, a i * a (σ i)

def totalPair [Fintype I] {M : Type} [AddCommMonoid M] (a : I → ℕ) (σ : Equiv.Perm I)
    (f : ℕ → ℕ → M) := ∑ i, f (a i) (a (σ i))

theorem uncross_sum [Fintype I] [DecidableEq I] {M : Type} [AddCommMonoid M]
    (a : I → ℕ) (σ : Equiv.Perm I) (f : ℕ → ℕ → M) {i j : I} (hne : i ≠ j) :
    totalPair a (σ * Equiv.swap i j) f + (f (a i) (a (σ i)) + f (a j) (a (σ j))) =
    totalPair a σ f + (f (a i) (a (σ j)) + f (a j) (a (σ i))) := by
  let T := (univ.erase i).erase j
  have hj : j ∈ univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne,mem_univ _⟩
  have he (τ : Equiv.Perm I) : totalPair a τ f =
      (∑ k ∈ T, f (a k) (a (τ k))) + f (a j) (a (τ j)) + f (a i) (a (τ i)) := by
    unfold totalPair T
    rw [Finset.sum_erase_add _ _ hj,Finset.sum_erase_add _ _ (mem_univ i)]
  have hs : (∑ k ∈ T, f (a k) (a ((σ * Equiv.swap i j) k))) =
      ∑ k ∈ T, f (a k) (a (σ k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hkj,hki⟩ := Finset.mem_erase.mp hk
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hki).1 hkj]
  rw [he,he σ,hs,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.swap_apply_right,Equiv.swap_apply_left]
  ac_rfl

theorem uncross_lowers [Fintype I] [DecidableEq I] {a : I → ℕ} {σ τ : Equiv.Perm I}
    (h : uncross a σ τ) : potential a τ < potential a σ := by
  obtain ⟨i,j,hi,hj,rfl⟩ := h
  have he := uncross_sum a σ (· * ·) (show i ≠ j from fun e => hi.ne (congrArg a e))
  have hx : a i * a (σ j) + a j * a (σ i) < a i * a (σ i) + a j * a (σ j) := by
    have h1 : (a i:ℤ) < a j := by exact_mod_cast hi
    have h2 : (a (σ i):ℤ) < a (σ j) := by exact_mod_cast hj
    have hh := mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
    zify
    linarith
  change totalPair a _ (· * ·) < totalPair a _ (· * ·)
  omega

theorem to_greedy [Fintype I] [DecidableEq I] (a : I → ℕ) (σ : Equiv.Perm I) :
    ∃ τ, Relation.ReflTransGen (uncross a) σ τ ∧ greedy a τ := by
  suffices ∀ n, ∀ μs, potential a μs = n → ∃ τ, Relation.ReflTransGen (uncross a) μs τ ∧ greedy a τ
    from this _ σ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro μs hn
    by_cases hg : greedy a μs
    · exact ⟨μs,.refl,hg⟩
    unfold greedy at hg
    push Not at hg
    obtain ⟨i,j,h1,h2⟩ := hg
    have h : uncross a μs (μs * Equiv.swap i j) := ⟨i,j,h1,h2,rfl⟩
    obtain ⟨τ,ht,hg⟩ := ih _ ((uncross_lowers h).trans_eq hn) _ rfl
    exact ⟨τ,.head h ht,hg⟩

theorem greedy_improves [Fintype I] [DecidableEq I] {a : I → ℕ} {σ τ : Equiv.Perm I}
    (ha : ∀ i, 0 < a i) (hp : 0 ≤ p) (h : Relation.ReflTransGen (uncross a) σ τ) :
    totalPair a σ (logEdge p) ≤ totalPair a τ (logEdge p) := by
  induction h with
  | refl => exact le_rfl
  | @tail μs τ _ step ih =>
    obtain ⟨i,j,hi,hj,rfl⟩ := step
    have he := uncross_sum a μs (logEdge p) (show i ≠ j from fun e => hi.ne (congrArg a e))
    have hh := logEdge_shift hp (ha i) hi.le (ha (μs i)) hj.le
    exact ih.trans (by linarith)

noncomputable def aboveD (l d : ℕ) : ℝ := if l ≤ d then 1 else 0
noncomputable def raised (l r a b : ℕ) := aboveD l a * aboveD r b
noncomputable def exactPair (l r a b : ℕ) : ℝ := if a=l ∧ b=r then 1 else 0
noncomputable def marginal [Fintype I] (a : I → ℕ) (f : ℕ → ℝ) := ∑ i, f (a i)

def sameMarginal [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ) (m n : ℝ) : Prop :=
  ∀ f, marginal a f / m = marginal b f / n

theorem greedy_threshold [Fintype I] {a : I → ℕ} {σ : Equiv.Perm I}
    (h : greedy a σ) (l r : ℕ) :
    totalPair a σ (raised l r) =
    max 0 (marginal a (aboveD l) + marginal a (aboveD r) - marginal a (fun _ => 1)) := by
  have hz : (∑ i, aboveD r (a (σ i))) = marginal a (aboveD r) :=
    Equiv.sum_comp σ (fun i => aboveD r (a i))
  rw [← hz,marginal,marginal,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,totalPair]
  have hu (i) : aboveD l (a i) + aboveD r (a (σ i)) - 1 ≤ raised l r (a i) (a (σ i)) := by
    unfold raised aboveD
    split_ifs <;> norm_num
  by_cases he : ∃ i, l ≤ a i ∧ r ≤ a (σ i)
  · obtain ⟨j,hj,hj'⟩ := he
    have hh (i) : raised l r (a i) (a (σ i)) = aboveD l (a i)+aboveD r (a (σ i))-1 := by
      unfold raised aboveD
      split_ifs with h1 h2 h3 <;> norm_num
      exact (h3 (hj'.trans (h i j (lt_of_not_ge h1 |>.trans_le hj)))).elim
    have hp : 0 ≤ ∑ i, raised l r (a i) (a (σ i)) := Finset.sum_nonneg (fun _ _ => by
      unfold raised aboveD
      split_ifs <;> norm_num)
    simp only [hh] at hp ⊢
    exact (max_eq_right hp).symm
  have h0 : (∑ i, raised l r (a i) (a (σ i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold raised aboveD
    split_ifs with h1 h2 <;> norm_num
    exact (he ⟨i,h1,h2⟩).elim
  rw [h0,max_eq_left ((sum_le_sum (fun i _ => hu i)).trans_eq h0)]

theorem greedy_corner [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ}
    {σ : Equiv.Perm I} {τ : Equiv.Perm J} {m n : ℝ}
    (h : greedy a σ) (h' : greedy b τ) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (he : sameMarginal a b m n) (l r : ℕ) :
    totalPair a σ (raised l r) / m = totalPair b τ (raised l r) / n := by
  rw [greedy_threshold h,greedy_threshold h',← max_div_div_right hm,← max_div_div_right hn,
    zero_div,zero_div,sub_div,sub_div,add_div,add_div,he,he,he]

theorem exact_sub [Fintype I] (a : I → ℕ) (σ : Equiv.Perm I) (l r : ℕ) :
    totalPair a σ (exactPair l r) = totalPair a σ (raised l r) -
      totalPair a σ (raised (l+1) r) - (totalPair a σ (raised l (r+1)) -
      totalPair a σ (raised (l+1) (r+1))) := by
  simp only [totalPair,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold exactPair raised aboveD
  split_ifs <;> first | norm_num;done | exfalso;omega

theorem pairing_expansion [Fintype I] (S : Finset ℕ) (a : I → ℕ) (σ : Equiv.Perm I)
    (hs : ∀ i, a i ∈ S) (f : ℕ → ℕ → ℝ) :
    totalPair a σ f = ∑ l ∈ S, ∑ r ∈ S, totalPair a σ (exactPair l r)*f l r := by
  simp only [totalPair,Finset.sum_mul]
  conv_rhs =>
    enter [2,l]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := S) (t := univ)]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem (a i) (hs i)]
  · rw [Finset.sum_eq_single_of_mem (a (σ i)) (hs (σ i))]
    · simp [exactPair]
    intro r _ hr
    simp [exactPair,Ne.symm hr]
  intro l _ hl
  simp [exactPair,Ne.symm hl]

theorem greedy_unique [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ}
    {σ : Equiv.Perm I} {τ : Equiv.Perm J} {m n : ℝ}
    (h : greedy a σ) (h' : greedy b τ) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (he : sameMarginal a b m n) (f : ℕ → ℕ → ℝ) :
    totalPair a σ f / m = totalPair b τ f / n := by
  have h1 (l r) : totalPair a σ (exactPair l r) / m = totalPair b τ (exactPair l r) / n := by
    rw [exact_sub,exact_sub]
    simp only [sub_div,greedy_corner h h' hm hn he]
  let S := univ.image a ∪ univ.image b
  have ha (i) : a i ∈ S := mem_union_left _ (Finset.mem_image_of_mem a (mem_univ i))
  have hb (j) : b j ∈ S := mem_union_right _ (Finset.mem_image_of_mem b (mem_univ j))
  rw [pairing_expansion S a σ ha,pairing_expansion S b τ hb]
  simp only [Finset.sum_div]
  refine sum_congr rfl fun l _ => sum_congr rfl fun r _ => ?_
  rw [mul_div_right_comm,h1,mul_div_right_comm]

theorem greedy_inverse {a : I → ℕ} {σ : Equiv.Perm I} (h : greedy a σ) : greedy a σ.symm := by
  intro i j hij
  by_contra! h'
  have hx := h _ _ h'
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hx
  exact hij.not_ge hx

theorem greedy_symm [Fintype I] {a : I → ℕ} {σ : Equiv.Perm I}
    (h : greedy a σ) (f : ℕ → ℕ → ℝ) :
    totalPair a σ (fun x y => f y x) = totalPair a σ f := by
  have he := greedy_unique (greedy_inverse h) h (m := 1) (n := 1) zero_le_one zero_le_one
    (fun _ => rfl) f
  rw [div_one,div_one] at he
  rw [← he]
  exact Fintype.sum_equiv σ _ _ (fun i => by simp)

abbrev Stubs := Σ i : V, ↥(nb G univ i)

noncomputable def stubD (x : Stubs G) := deg G univ x.1

noncomputable def turnStub (x : Stubs G) : Stubs G :=
  ⟨x.2.val,x.1,(nb_mem G).mpr ⟨mem_univ _,((nb_mem G).mp x.2.property).2.symm⟩⟩

noncomputable def originalPairs : Equiv.Perm (Stubs G) :=
  ⟨turnStub G,turnStub G,fun _ => rfl,fun _ => rfl⟩

noncomputable def arcSum (f : ℕ → ℕ → ℝ) :=
  ∑ i, ∑ j ∈ nb G univ i, f (deg G univ i) (deg G univ j)

omit [DecidableEq V] in
theorem stub_pos (x : Stubs G) : 0 < stubD G x :=
  deg_pos G (mem_univ _) ((nb_mem G).mp x.2.property).2

omit [DecidableEq V] in
theorem stub_arcs (f : ℕ → ℕ → ℝ) :
    totalPair (stubD G) (originalPairs G) f = arcSum G f := by
  rw [totalPair,Fintype.sum_sigma,arcSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_coe_sort (nb G univ i) (fun j => f (deg G univ i) (deg G univ j))

omit [DecidableEq V] in
theorem arc_swap (f : ℕ → ℕ → ℝ) :
    arcSum G (fun a b => f b a) = arcSum G f :=
  swap_sums G univ univ (fun i j => f (deg G univ i) (deg G univ j))

omit [DecidableEq V] in
theorem stub_to_vertex (f : ℕ → ℝ) :
    marginal (stubD G) f = vertexSum G (fun i => (i:ℝ)*f i) := by
  change totalPair (stubD G) (originalPairs G) (fun i _ => f i) = _
  rw [stub_arcs,arcSum,vertexSum]
  simp only [deg,Finset.sum_const,nsmul_eq_mul]

omit [DecidableEq V] in
theorem mass_nonzero (f : ℕ → ℝ) :
    vertexSum G f = (isoNum G univ:ℝ)*f 0 + arcSum G (fun a _ => f a/a) := by
  rw [vertexSum,isoNum,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter,arcSum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  change f (deg G univ i) = _ + (deg G univ i:ℝ) * (f (deg G univ i) / deg G univ i)
  by_cases hd : deg G univ i = 0
  · simp [hd]
  rw [ite_eq_right hd,zero_add,mul_div_cancel₀ _ (by exact_mod_cast hd)]

omit [DecidableEq V] in
theorem iso_vertex : vertexSum G (fun d => if d=0 then 1 else 0) = isoNum G univ := by
  rw [vertexSum,Finset.sum_boole,isoNum]

omit [DecidableEq V] in
theorem iso_law {ρ : Degrees} (h : matchesLaw G ρ) :
    (isoNum G univ:ℝ)/(Fintype.card V:ℝ) = (ρ 0:ℝ) := by
  have hn : 0 < (Fintype.card V:ℝ) := by exact_mod_cast h.1
  rw [isoNum,h.2,mul_div_cancel_left₀ _ hn.ne']

omit [DecidableEq V] in
theorem law_marginal [Fintype W] (H : SimpleGraph W) {ρ : Degrees}
    (hg : matchesLaw G ρ) (hh : matchesLaw H ρ) :
    sameMarginal (stubD G) (stubD H) (Fintype.card V) (Fintype.card W) := by
  intro f
  have hn : 0 < (Fintype.card V:ℝ) := by exact_mod_cast hg.1
  have hm : 0 < (Fintype.card W:ℝ) := by exact_mod_cast hh.1
  rw [stub_to_vertex,stub_to_vertex,law_sums G hg,law_sums H hh,
    mul_div_cancel_left₀ _ hn.ne',mul_div_cancel_left₀ _ hm.ne']

noncomputable def sumDegrees (f : ℕ → ℕ → ℝ) :=
  sumEdges G univ (fun i j => f (deg G univ i) (deg G univ j))

omit [DecidableEq V] in
theorem edge_to_arc {f : ℕ → ℕ → ℝ} (hs : ∀ i j, f i j = f j i) :
    arcSum G f = 2*sumDegrees G f := by
  rw [arcSum,← split_edges G univ (fun i j => f (deg G univ i) (deg G univ j)),two_mul]
  unfold sumDegrees sumEdges
  simp only [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  exact hs _ _

omit [DecidableEq V] in
theorem log_bound_eq (hp : 0 ≤ p) :
    log (ub G univ p) = (isoNum G univ:ℝ) * log (1+p) + arcSum G (logEdge p)/2 := by
  have h (i j : V) : 0 < pairVal G univ p i j :=
    edgeVal_pos hp hp (by positivity) (by positivity)
  have he (i : V) : 0 < ∏ j ∈ (nb G univ i).filter (earlier i), pairVal G univ p i j :=
    prod_pos (fun j _ => h i j)
  have hx : 0 < onEdges G univ (pairVal G univ p) := prod_pos (fun i _ => he i)
  rw [ub,isos_exp,Real.log_mul (by positivity) hx.ne',Real.log_pow,
      edge_to_arc G (logEdge_comm p),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine congrArg₂ (· + ·) rfl ?_
  rw [onEdges,Real.log_prod (fun i _ => (he i).ne')]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.log_prod (fun j _ => (h i j).ne')]
  exact Finset.sum_congr rfl fun j _ => logEdge_comm _ _ _

noncomputable def logMaxG (p : ℝ) := log (ub G univ p)/(Fintype.card V:ℝ)

theorem log_upper (hp : 0 < p) : log (normPoly G p) ≤ logMaxG G p ∧
    (threeStep G univ → log (normPoly G p) = logMaxG G p) := by
  rw [log_normal G hp.le,logMaxG]
  exact ⟨div_le_div_of_nonneg_right (Real.log_le_log (poly_positive G hp.le)
    (ub_global G hp).1) (by positivity),fun h => by rw [(ub_global G hp).2.mpr h]⟩

omit [DecidableEq V] in
theorem log_max_law {ρ : Degrees} (h : matchesLaw G ρ) (hp : 0 < p) :
    logMaxG G p = (ρ 0:ℝ)*log (1+p) + arcSum G (logEdge p)/(Fintype.card V:ℝ)/2 := by
  rw [logMaxG,log_bound_eq G hp.le,add_div,mul_div_right_comm,iso_law G h,div_right_comm]

abbrev Seats (a : I → ℕ) := Σ i, Fin (a i)
abbrev BlockVerts (a b : I → ℕ) (k : ℕ) := Seats b ⊕ (Seats a ⊕ Fin k)

def bipLayout (a b : I → ℕ) (k : ℕ) : SimpleGraph (BlockVerts a b k) :=
  crossG (fun x y => match y with
    | .inl z => x.1 = z.1
    | .inr _ => False)

def seatL (a b : I → ℕ) (k : ℕ) (i : I) : Fin (b i) ↪ BlockVerts a b k :=
  ⟨fun j => .inl ⟨i,j⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2⟩

def seatR (a b : I → ℕ) (k : ℕ) (i : I) : Fin (a i) ↪ BlockVerts a b k :=
  ⟨fun j => .inr (.inl ⟨i,j⟩),fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2⟩

theorem layout_blocks [Fintype I] (a b : I → ℕ) (k : ℕ) :
    threeStep (bipLayout a b k) univ := by
  rintro (x|y|z) _ (u|v|w) _ (t|s|r) _ (m|n|o) _ h1 h2 h3 <;>
    simp only [bipLayout,crossG] at h1 h2 h3 ⊢
  · exact h1.trans (h2.symm.trans h3)
  exact h3.trans (h2.symm.trans h1)

theorem layout_left [Fintype I] (a b : I → ℕ) (k : ℕ) (i : I) (j : Fin (b i)) :
    nb (bipLayout a b k) univ (.inl ⟨i,j⟩) = univ.map (seatR a b k i) := by
  ext x
  rw [nb_mem,Finset.mem_map]
  constructor
  · rintro ⟨_,ha⟩
    rcases x with y|⟨u,v⟩|t <;> simp only [bipLayout,crossG] at ha
    subst u
    exact ⟨v,mem_univ _,rfl⟩
  rintro ⟨t,_,rfl⟩
  exact ⟨mem_univ _,rfl⟩

theorem layout_right [Fintype I] (a b : I → ℕ) (k : ℕ) (i : I) (j : Fin (a i)) :
    nb (bipLayout a b k) univ (.inr (.inl ⟨i,j⟩)) = univ.map (seatL a b k i) := by
  ext x
  rw [nb_mem,Finset.mem_map]
  constructor
  · rintro ⟨_,ha⟩
    rcases x with ⟨u,v⟩|y <;> simp only [bipLayout,crossG] at ha
    subst u
    exact ⟨v,mem_univ _,rfl⟩
  rintro ⟨t,_,rfl⟩
  exact ⟨mem_univ _,rfl⟩

theorem layout_none [Fintype I] (a b : I → ℕ) (k : ℕ) (j : Fin k) :
    nb (bipLayout a b k) univ (.inr (.inr j)) = ∅ := by
  ext x
  cases x <;> simp [nb_mem,bipLayout,crossG]

theorem layout_degL [Fintype I] (a b : I → ℕ) (k : ℕ) (i : I) (j : Fin (b i)) :
    deg (bipLayout a b k) univ (.inl ⟨i,j⟩) = a i := by
  rw [deg,layout_left,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem layout_degR [Fintype I] (a b : I → ℕ) (k : ℕ) (i : I) (j : Fin (a i)) :
    deg (bipLayout a b k) univ (.inr (.inl ⟨i,j⟩)) = b i := by
  rw [deg,layout_right,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem layout_degN [Fintype I] (a b : I → ℕ) (k : ℕ) (j : Fin k) :
    deg (bipLayout a b k) univ (.inr (.inr j)) = 0 := by
  rw [deg,layout_none,Finset.card_empty]

theorem layout_vertices [Fintype I] (a b : I → ℕ) (k : ℕ) (f : ℕ → ℝ) :
    vertexSum (bipLayout a b k) f =
      (∑ i, ((b i:ℝ)*f (a i) + (a i:ℝ)*f (b i))) + k*f 0 := by
  simp only [vertexSum,Fintype.sum_sum_type,Fintype.sum_sigma,layout_degL,layout_degR,layout_degN,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_add_distrib,add_assoc]

theorem layout_arcs [Fintype I] (a b : I → ℕ) (k : ℕ) (f : ℕ → ℕ → ℝ) :
    arcSum (bipLayout a b k) f =
    ∑ i, ((a i:ℝ)*b i)*(f (a i) (b i) + f (b i) (a i)) := by
  simp only [arcSum,Fintype.sum_sum_type,Fintype.sum_sigma,layout_degL,layout_degR,
    layout_left,layout_right,layout_none,Finset.sum_map]
  have hr (i) (x : Fin (a i)) : deg (bipLayout a b k) univ (seatR a b k i x) = b i :=
    layout_degR a b k i x
  have hl (i) (x : Fin (b i)) : deg (bipLayout a b k) univ (seatL a b k i x) = a i :=
    layout_degL a b k i x
  simp only [hr,hl,Finset.sum_empty,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_zero,add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def ample (a : I → ℕ) (n : ℕ) :=
  0 < n ∧ (∀ i j, a i * a j ∣ n) ∧ ∀ i j k l, a i * a j * a k * a l ∣ n

theorem ample_exists [Fintype I] {a : I → ℕ} (ha : ∀ i, 0 < a i) :
    ∃ n, ample a n := by
  let s := ∏ i, a i
  have hs : 0 < s := Finset.prod_pos fun i _ => ha i
  have hd (i) : a i ∣ s := Finset.dvd_prod_of_mem _ (mem_univ i)
  exact ⟨s*s*s*s,by positivity,fun i j => dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (mul_dvd_mul (hd i) (hd j)) _) _,
    fun i j k l => mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (hd i) (hd j)) (hd k)) (hd l)⟩

theorem realize_layout [Fintype I] [DecidableEq I] {a : I → ℕ} (σ : Equiv.Perm I)
    {n : ℕ} (hn : ample a n) (ha : ∀ i, 0 < a i) (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
      threeStep H univ ∧ isoNum H univ = k ∧
      ∀ f, arcSum H f = (n:ℝ)*(totalPair a σ f + totalPair a σ (fun i j => f j i)) := by
  let c (i : I) := n / (a i * a (σ i))
  let D := Σ i, Fin (c i)
  let u : D → ℕ := fun x => a x.1
  let v : D → ℕ := fun x => a (σ x.1)
  refine ⟨BlockVerts u v k,inferInstance,inferInstance,bipLayout u v k,layout_blocks u v k,?_,?_⟩
  · have hh := layout_vertices u v k (fun t => if t = 0 then (1:ℝ) else 0)
    have hu (x : D) : u x ≠ 0 := (ha x.1).ne'
    have hv (x : D) : v x ≠ 0 := (ha (σ x.1)).ne'
    rw [iso_vertex] at hh
    simpa [hu,hv] using hh
  intro f
  rw [layout_arcs,Fintype.sum_sigma,totalPair,totalPair,← Finset.sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hh : (c i:ℝ)*((a i:ℝ)*a (σ i)) = n := by
    exact_mod_cast Nat.div_mul_cancel (hn.2.1 i (σ i))
  simp only [u,v,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,hh]

omit [DecidableEq V] in
theorem realize_stubs (σ : Equiv.Perm (Stubs G)) {n : ℕ} (hn : ample (stubD G) n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
      threeStep H univ ∧ isoNum H univ = 2*n*isoNum G univ ∧
      (∀ f, arcSum H f = (n:ℝ)*(totalPair (stubD G) σ f +
        totalPair (stubD G) σ (fun i j => f j i))) ∧
      (∀ f, vertexSum H f = 2*(n:ℝ)*vertexSum G f) ∧ Fintype.card W = 2*n*Fintype.card V := by
  obtain ⟨W,wf,wd,H,hb,hi,he⟩ := realize_layout σ hn (stub_pos G) (2*n*isoNum G univ)
  have hv (f) : vertexSum H f = 2*(n:ℝ)*vertexSum G f := by
    let g := fun d : ℕ => f d / (d:ℝ)
    have h0 : arcSum G (fun i _ => g i) = marginal (stubD G) g :=
      (stub_arcs G _).symm
    have h1 : totalPair (stubD G) σ (fun i _ => g i) = marginal (stubD G) g := rfl
    have h2 : totalPair (stubD G) σ (fun _ j => g j) = marginal (stubD G) g :=
      Equiv.sum_comp σ (fun i => g (stubD G i))
    rw [mass_nonzero H,mass_nonzero G,hi,he]
    change ((↑(2*n*isoNum G univ):ℝ)*f 0 + (n:ℝ) *
      (totalPair (stubD G) σ (fun i _ => g i) + totalPair (stubD G) σ (fun _ j => g j))) =
      2*n*((isoNum G univ:ℝ)*f 0 + arcSum G (fun i _ => g i))
    rw [h0,h1,h2]
    push_cast
    ring
  refine ⟨W,wf,wd,H,hb,hi,he,hv,?_⟩
  have hs := hv (fun _ => 1)
  simp only [vertexSum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
  exact_mod_cast hs

theorem exact_present [Fintype I] (a : I → ℕ) (σ : Equiv.Perm I) (l r : ℕ) :
    0 < totalPair a σ (exactPair l r) ↔ ∃ i, a i = l ∧ a (σ i) = r := by
  have hh (i) (_ : i ∈ univ) : 0 ≤ exactPair l r (a i) (a (σ i)) := by
    unfold exactPair
    split <;> norm_num
  rw [totalPair,Finset.sum_pos_iff_of_nonneg hh]
  simp [exactPair]
  apply exists_congr
  intro i
  split <;> simp_all

theorem greedy_of_same [Fintype I] [Fintype J] {a : I → ℕ} {b : J → ℕ}
    {σ : Equiv.Perm I} {τ : Equiv.Perm J} {m : ℝ} (hg : greedy a σ) (hm : 0 ≤ m)
    (hd : ∀ f : ℕ → ℕ → ℝ, totalPair b τ f = m*totalPair a σ f) :
    greedy b τ := by
  have he (j : J) : ∃ i, a i = b j ∧ a (σ i) = b (τ j) := by
    have hx := (exact_present b τ (b j) (b (τ j))).mpr ⟨j,rfl,rfl⟩
    rw [hd] at hx
    exact (exact_present _ _ _ _).mp (pos_of_mul_pos_right hx hm)
  intro i j hij
  obtain ⟨x,hx,hx'⟩ := he i
  obtain ⟨y,hy,hy'⟩ := he j
  rw [← hx,← hy] at hij
  rw [← hx',← hy']
  exact hg x y hij

def oppositelyPaired : Prop :=
  ∀ u v x y, G.Adj u v → G.Adj x y → deg G univ u < deg G univ x →
    deg G univ y ≤ deg G univ v

omit [DecidableEq V] in
theorem opposite_iff : oppositelyPaired G ↔ greedy (stubD G) (originalPairs G) := by
  constructor
  · intro h i j
    exact h i.1 i.2.val j.1 j.2.val ((nb_mem G).mp i.2.property).2 ((nb_mem G).mp j.2.property).2
  intro h u v x y huv hxy
  exact h ⟨u,v,(nb_mem G).mpr ⟨mem_univ _,huv⟩⟩ ⟨x,y,(nb_mem G).mpr ⟨mem_univ _,hxy⟩⟩

omit [DecidableEq V] in
theorem greedy_realized {ρ : Degrees} (h : probLaw ρ) (hm : matchesLaw G ρ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
      matchesLaw H ρ ∧ threeStep H univ ∧ oppositelyPaired H := by
  obtain ⟨σ,_,hg⟩ := to_greedy (stubD G) (originalPairs G)
  obtain ⟨n,hn⟩ := ample_exists (stub_pos G)
  obtain ⟨W,wf,wd,H,hb,_,he,hv,_⟩ := realize_stubs G σ hn
  refine ⟨W,wf,wd,H,?_,hb,(opposite_iff H).mpr ?_⟩
  · have hn' : 0 < 2*n*Fintype.card V := Nat.mul_pos (Nat.mul_pos (by decide) hn.1) hm.1
    apply (law_of_sums H h hn' ?_).2
    intro f
    rw [hv,law_sums G hm]
    push_cast
    ring
  refine greedy_of_same hg (m := 2*(n:ℝ)) (by positivity) ?_
  intro f
  rw [stub_arcs,he,greedy_symm hg]
  ring

theorem greedy_upper {ρ : Degrees} (hm : matchesLaw G ρ)
    [Fintype W] [DecidableEq W] (H : SimpleGraph W) (hh : matchesLaw H ρ)
    (hb : threeStep H univ) (hg : oppositelyPaired H) (hp : 0 < p) :
    normPoly G p ≤ normPoly H p := by
  obtain ⟨σ,hs,hg'⟩ := to_greedy (stubD G) (originalPairs G)
  have he := greedy_unique hg' ((opposite_iff H).mp hg) (by positivity) (by positivity)
    (law_marginal G H hm hh) (logEdge p)
  have h1 := greedy_improves (stub_pos G) hp.le hs
  rw [stub_arcs] at h1
  rw [stub_arcs] at he
  rw [← Real.log_le_log_iff (norm_positive G hp.le) (norm_positive H hp.le),
    (log_upper H hp).2 hb,log_max_law H hh hp]
  refine (log_upper G hp).1.trans ?_
  rw [log_max_law G hm hp,← he]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right h1 (by positivity)) (by norm_num))

def claim_68 : Prop :=
  ∀ (ρ : Degrees) (p : ℝ), probLaw ρ → 0 < p →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
      matchesLaw H ρ ∧ threeStep H univ ∧ oppositelyPaired H ∧
      IsGreatest (valuesLaw ρ p) (normPoly H p)

theorem prove_claim_68 : claim_68 := by
  intro ρ p h hp
  obtain ⟨_,_,_,G,hm,_⟩ := realize_cliques ρ h
  obtain ⟨W,wf,wd,H,hh,hb,hg⟩ := greedy_realized G h hm
  refine ⟨W,wf,wd,H,hh,hb,hg,⟨W,wf,wd,H,hh,rfl⟩,?_⟩
  rintro _ ⟨V,vf,vd,K,hk,rfl⟩
  exact greedy_upper K hk H hh hb hg hp

def claim_69 : Prop :=
  ∀ (ρ : Degrees) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    probLaw ρ → matchesLaw G ρ → matchesLaw H ρ → threeStep G univ → threeStep H univ →
    oppositelyPaired G → oppositelyPaired H →
    (∀ d e : ℕ, arcSum G (exactPair d e)/(Fintype.card V:ℝ) =
      arcSum H (exactPair d e)/(Fintype.card W:ℝ)) ∧
    ∀ p : ℝ, 0 < p → normPoly G p = normPoly H p

theorem prove_claim_69 : claim_69 := by
  intro ρ V W _ _ G H _ hg hh bg bh eg eh
  constructor
  · intro d e
    rw [← stub_arcs,← stub_arcs]
    exact greedy_unique ((opposite_iff G).mp eg) ((opposite_iff H).mp eh)
      (by positivity) (by positivity) (law_marginal G H hg hh) _
  intro p hp
  exact le_antisymm (greedy_upper G hg H hh bh eh hp) (greedy_upper H hh G hg bg eg hp)

noncomputable def sizeEdges := sumDegrees G (fun _ _ => 1)

def samePairs [Fintype W] (H : SimpleGraph W) : Prop :=
  ∀ f : ℕ → ℕ → ℝ, (∀ i j, f i j = f j i) →
    sumDegrees G f / sizeEdges G = sumDegrees H f / sizeEdges H

omit [DecidableEq V] in
theorem iso_zero : isoNum G univ = 0 ↔ noIso G univ := by
  rw [isoNum,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  simp [noIso,Nat.pos_iff_ne_zero]

omit [DecidableEq V] in
theorem size_pos (hv : 0 < Fintype.card V) (hi : noIso G univ) : 0 < sizeEdges G := by
  have hx : 0 < arcSum G (fun _ _ => 1) := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hv
    refine Finset.sum_pos (fun i hi' => ?_) ⟨v,mem_univ _⟩
    exact Finset.sum_pos (fun _ _ => one_pos) (Finset.card_pos.mp (hi i hi'))
  rw [edge_to_arc G (fun _ _ => rfl)] at hx
  exact pos_of_mul_pos_right hx (by norm_num)

omit [DecidableEq V] in
theorem size_by_pairs (hi : noIso G univ) :
    sumDegrees G (fun a b => 1/(a:ℝ)+1/(b:ℝ)) = Fintype.card V := by
  rw [sumDegrees,split_edges G univ (fun i _ => 1/(deg G univ i:ℝ))]
  have hh := mass_nonzero G (fun _ => 1)
  rw [(iso_zero G).mpr hi] at hh
  simpa [vertexSum,arcSum] using hh.symm

omit [DecidableEq V] in
theorem pairs_log [Fintype W] (H : SimpleGraph W) (hg : 0 < Fintype.card V)
    (hh : 0 < Fintype.card W) (hi : noIso G univ) (hj : noIso H univ)
    (he : samePairs G H) (hp : 0 < p) : logMaxG G p = logMaxG H p := by
  have h1 := he (logEdge p) (logEdge_comm p)
  have h2 := he (fun a b => 1/(a:ℝ)+1/(b:ℝ)) (fun _ _ => add_comm _ _)
  rw [size_by_pairs G hi,size_by_pairs H hj] at h2
  have hx := congrArg₂ (fun x y : ℝ => x/y) h1 h2
  rw [div_div_div_cancel_right₀ (size_pos G hg hi).ne',
      div_div_div_cancel_right₀ (size_pos H hh hj).ne'] at hx
  rw [logMaxG,logMaxG,log_bound_eq G hp.le,log_bound_eq H hp.le,(iso_zero G).mpr hi,
    (iso_zero H).mpr hj,edge_to_arc G (logEdge_comm p),edge_to_arc H (logEdge_comm p)]
  simpa only [Nat.cast_zero,zero_mul,zero_add,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    using hx

omit [DecidableEq V] in
theorem realize_samePairs (hv : 0 < Fintype.card V) (hi : noIso G univ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
      0 < Fintype.card W ∧ noIso H univ ∧ samePairs G H ∧ threeStep H univ := by
  obtain ⟨n,hn⟩ := ample_exists (stub_pos G)
  obtain ⟨W,wf,wd,H,hb,h0,he,_,hc⟩ := realize_stubs G (originalPairs G) hn
  have hu : noIso H univ := (iso_zero H).mp (by rw [h0,(iso_zero G).mpr hi,mul_zero])
  have hp : 0 < n := hn.1
  refine ⟨W,wf,wd,H,by rw [hc];positivity,hu,?_,hb⟩
  have hx (f : ℕ → ℕ → ℝ) (hs : ∀ i j, f i j = f j i) :
      sumDegrees H f = 2*n*sumDegrees G f := by
    have ha := he f
    rw [stub_arcs,stub_arcs,arc_swap G f,edge_to_arc H hs,edge_to_arc G hs] at ha
    linarith
  intro f hs
  rw [sizeEdges,sizeEdges,hx f hs,hx _ (fun _ _ => rfl),mul_div_mul_left _ _ (by positivity)]

def claim_70 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 0 < Fintype.card V → noIso G univ →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
      0 < Fintype.card W ∧ noIso H univ ∧ samePairs G H ∧
      bicliqueDecomp H univ (fun _ _ => True) ∧
      ∀ (U : Type) [Fintype U] (K : SimpleGraph U), 0 < Fintype.card U → noIso K univ →
        samePairs G K → (indep K univ:ℝ)^(1/(Fintype.card U:ℝ)) ≤
          (indep H univ:ℝ)^(1/(Fintype.card W:ℝ))

theorem prove_claim_70 : claim_70 := by
  intro V _ G hv hi
  obtain ⟨W,wf,wd,H,hw,hj,he,hb⟩ := realize_samePairs G hv hi
  refine ⟨W,wf,wd,H,hw,hj,he,(bi_decomp_iff H hj _ (fun _ _ _ => trivial)).mpr hb,?_⟩
  intro U _ K hu hk hs
  have he' : logMaxG K 1 = logMaxG H 1 := (pairs_log G K hv hu hi hk hs one_pos).symm.trans
    (pairs_log G H hv hw hi hj he one_pos)
  have hx := (log_upper K one_pos).1.trans_eq (he'.trans ((log_upper H one_pos).2 hb).symm)
  have h := (Real.log_le_log_iff (norm_positive K zero_le_one) (norm_positive H zero_le_one)).mp hx
  simpa only [normPoly,part_one] using h

abbrev Inventory := (ℕ → ℕ → ℝ) → ℝ

def unorderedValue (f : ℕ → ℕ → ℝ) (a b : ℕ) := f (min a b) (max a b)

theorem unordered_comm (f : ℕ → ℕ → ℝ) (a b : ℕ) :
    unorderedValue f a b = unorderedValue f b a := by
  rw [unorderedValue,unorderedValue,min_comm,max_comm]

noncomputable def blockEval (f : ℕ → ℕ → ℝ) (a b : ℕ) :=
  unorderedValue f a b / ((a:ℝ)*b)

theorem blockEval_comm (f : ℕ → ℕ → ℝ) (a b : ℕ) :
    blockEval f a b = blockEval f b a := by
  rw [blockEval,blockEval,unordered_comm f a b,mul_comm]

noncomputable def inventory : Inventory := fun f => sumDegrees G (blockEval f)

theorem inventory_sides (A B : Finset V) (hs : sides G univ A B) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ A ∪ B, ∑ j ∈ nb G univ i, blockEval f (deg G univ i) (deg G univ j)) =
    2 * unorderedValue f A.card B.card := by
  have h (U T : Finset V) (hu : U.Nonempty) (ht : T.Nonempty)
      (he : ∀ i ∈ U, nb G univ i = T) (he' : ∀ j ∈ T, nb G univ j = U) :
      (∑ i ∈ U, ∑ j ∈ nb G univ i, blockEval f (deg G univ i) (deg G univ j)) =
      unorderedValue f T.card U.card := by
    have hh : 0 < (U.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hu
    have hh' : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
    have hm (i) (hi : i ∈ U) : (∑ j ∈ nb G univ i,
        blockEval f (deg G univ i) (deg G univ j)) =
        ∑ _j ∈ T, blockEval f T.card U.card := by
      rw [he i hi]
      exact sum_congr rfl fun j hj => by rw [deg,deg,he i hi,he' j hj]
    rw [Finset.sum_congr rfl hm,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,blockEval]
    field_simp
  rw [Finset.sum_union hs.2.2.1,h A B hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2,
    h B A hs.2.1 hs.1 hs.2.2.2.2 hs.2.2.2.1,unordered_comm f B.card,two_mul]

theorem inventory_decomposition (hg : bicliqueDecomp G univ (fun _ _ => True)) :
    ∃ (J : Type) (_ : Fintype J) (a b : J → ℕ),
      (∀ j, 0 < a j ∧ 0 < b j) ∧ ∀ f, inventory G f = ∑ j, unorderedValue f (a j) (b j) := by
  obtain ⟨P,hu,hp,h⟩ := hg
  have h1 (C : ↥P) := h C.val C.property
  choose A B hb using h1
  refine ⟨↥P,inferInstance,fun i => (A i).card,fun i => (B i).card,fun i =>
    ⟨Finset.card_pos.mpr (hb i).2.1.1,Finset.card_pos.mpr (hb i).2.1.2.1⟩,?_⟩
  intro f
  have he : arcSum G (blockEval f) = 2 * ∑ j, unorderedValue f (A j).card (B j).card := by
    let g := fun i => ∑ j ∈ nb G univ i, blockEval f (deg G univ i) (deg G univ j)
    change (∑ i ∈ (univ : Finset V), g i) = _
    rw [← hu,Finset.sum_biUnion hp,← Finset.sum_coe_sort P (fun C => ∑ i ∈ id C,g i),Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [id_eq,(hb j).1]
    exact inventory_sides G (A j) (B j) (hb j).2.1 f
  rw [edge_to_arc G (blockEval_comm f)] at he
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he

def validStock (S : Inventory) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a b c : J → ℕ), (∀ i, 0 < a i ∧ 0 < b i) ∧
    ∀ f, S f = ∑ i, (c i:ℝ)*unorderedValue f (a i) (b i)

def batchExchange (S T : Inventory) : Prop :=
  ∃ (a b c d k : ℕ) (R : Inventory), 0 < a ∧ a < b ∧ 0 < c ∧ c < d ∧ 0 < k ∧ validStock R ∧
    (∀ f, S f = R f + k*((b:ℝ)*d*unorderedValue f a c + (a:ℝ)*c*unorderedValue f b d)) ∧
    (∀ f, T f = R f + k*((b:ℝ)*c*unorderedValue f a d + (a:ℝ)*d*unorderedValue f b c))

noncomputable def stock [Fintype I] (n : ℕ) (a : I → ℕ) (σ : Equiv.Perm I) : Inventory :=
  fun f => (n:ℝ)*totalPair a σ (blockEval f)

theorem stock_div [Fintype I] {n : ℕ} {a : I → ℕ} (hn : ample a n) (σ : Equiv.Perm I)
    (i : I) (f : ℕ → ℕ → ℝ) :
    (n:ℝ) * blockEval f (a i) (a (σ i)) =
      ((n / (a i*a (σ i)):ℕ):ℝ) * unorderedValue f (a i) (a (σ i)) := by
  rw [blockEval,Nat.cast_div_charZero (hn.2.1 i (σ i)),Nat.cast_mul]
  ring

theorem stock_valid [Fintype I] {n : ℕ} {a : I → ℕ} (hn : ample a n)
    (ha : ∀ i, 0 < a i) (σ : Equiv.Perm I) : validStock (stock n a σ) := by
  refine ⟨I,inferInstance,a,fun i => a (σ i),fun i => n / (a i*a (σ i)),
    fun i => ⟨ha i,ha _⟩,fun f => ?_⟩
  rw [stock,totalPair,Finset.mul_sum]
  exact sum_congr rfl fun i _ => stock_div hn σ i f

theorem uncross_is_exchange [Fintype I] [DecidableEq I] {n : ℕ} {a : I → ℕ}
    {σ τ : Equiv.Perm I} (hn : ample a n) (ha : ∀ i, 0 < a i) (h : uncross a σ τ) :
    batchExchange (stock n a σ) (stock n a τ) := by
  obtain ⟨i,j,hi,hj,rfl⟩ := h
  obtain ⟨k,hk⟩ := hn.2.2 i j (σ i) (σ j)
  have hk' : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0,mul_zero] at hk
    exact hn.1.ne' hk
  have hx : i ≠ j := fun e => hi.ne (congrArg a e)
  let T := (univ.erase i).erase j
  let R : Inventory := fun f => (n:ℝ) * ∑ x ∈ T, blockEval f (a x) (a (σ x))
  have hr : validStock R := by
    refine ⟨↥T,inferInstance,fun t => a t.val,fun t => a (σ t.val),
      fun t => n/(a t.val*a (σ t.val)),fun t => ⟨ha _,ha _⟩,?_⟩
    intro f
    unfold R
    rw [← Finset.sum_coe_sort,Finset.mul_sum]
    exact sum_congr rfl fun t _ => stock_div hn σ t.val f
  have hp : j ∈ univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hx,mem_univ _⟩
  have he (τ : Equiv.Perm I) (hh : ∀ x ∈ T, τ x = σ x) (f : ℕ → ℕ → ℝ) :
      stock n a τ f = R f + (n:ℝ) *
        (blockEval f (a i) (a (τ i)) + blockEval f (a j) (a (τ j))) := by
    rw [stock,totalPair,← Finset.sum_erase_add _ _ (mem_univ i),← Finset.sum_erase_add _ _ hp]
    have ht : (∑ x ∈ T, blockEval f (a x) (a (τ x))) =
        ∑ x ∈ T, blockEval f (a x) (a (σ x)) := sum_congr rfl fun x hx' => by rw [hh x hx']
    unfold R
    rw [show (univ.erase i).erase j = T from rfl,ht]
    ring
  have hi' := ha i
  have hj' := ha j
  have hu := ha (σ i)
  have hv := ha (σ j)
  refine ⟨a i,a j,a (σ i),a (σ j),k,R,hi',hi,hu,hj,hk',hr,?_,?_⟩
  · intro f
    rw [he σ (fun _ _ => rfl)]
    refine congrArg₂ (· + ·) rfl ?_
    rw [hk,blockEval,blockEval]
    push_cast
    field_simp
  have ht (x) (hx' : x ∈ T) : (σ * Equiv.swap i j) x = σ x := by
    obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hx'
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp h2).1 h1]
  intro f
  rw [he _ ht,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.Perm.mul_apply,Equiv.swap_apply_right]
  refine congrArg₂ (· + ·) rfl ?_
  rw [hk,blockEval,blockEval]
  push_cast
  field_simp

def claim_71 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    noIso G univ → bicliqueDecomp G univ (fun _ _ => True) →
    ∃ (k : ℕ) (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
      0 < k ∧ Fintype.card W = k*Fintype.card V ∧ noIso H univ ∧
      bicliqueDecomp H univ (fun _ _ => True) ∧ oppositelyPaired H ∧
      (∀ f, vertexSum H f = (k:ℝ)*vertexSum G f) ∧
      Relation.ReflTransGen batchExchange (fun f => (k:ℝ)*inventory G f) (inventory H) ∧
      ∀ p, 0 < p → indPoly G univ p ^ k ≤ indPoly H univ p

theorem prove_claim_71 : claim_71 := by
  intro V _ _ G hi hb
  obtain ⟨n,hn⟩ := ample_exists (stub_pos G)
  obtain ⟨σ,hs,hg⟩ := to_greedy (stubD G) (originalPairs G)
  obtain ⟨W,wf,wd,H,ht,hi',he,hv,hc⟩ := realize_stubs G σ hn
  have hx : noIso H univ := (iso_zero H).mp (by rw [hi',(iso_zero G).mpr hi,mul_zero])
  have hd (f : ℕ → ℕ → ℝ) : arcSum H f = 2*(n:ℝ)*totalPair (stubD G) σ f := by
    rw [he,greedy_symm hg]
    ring
  have hn' : 0 < n := hn.1
  have h0 : (fun f => ((↑(2*n):ℝ))*inventory G f) = stock n (stubD G) (originalPairs G) := by
    funext f
    rw [stock,stub_arcs,edge_to_arc G (blockEval_comm f),inventory]
    push_cast
    ring
  have h1 : inventory H = stock n (stubD G) σ := by
    funext f
    have hh := hd (blockEval f)
    rw [edge_to_arc H (blockEval_comm f)] at hh
    unfold inventory stock
    linarith
  refine ⟨2*n,W,wf,wd,H,by positivity,hc,hx,(bi_decomp_iff H hx _ (fun _ _ _ => trivial)).mpr ht,
    (opposite_iff H).mpr (greedy_of_same hg (m := 2*(n:ℝ)) (by positivity) ?_),?_,?_,?_⟩
  · intro f
    rw [stub_arcs,hd]
  · intro f
    rw [hv]
    push_cast
    rfl
  · rw [h0,h1]
    exact Relation.ReflTransGen.lift (stock n (stubD G)) (fun _ _ h =>
      uncross_is_exchange hn (stub_pos G) h) _ _ hs
  intro p hp
  have hh := greedy_improves (stub_pos G) hp.le hs
  rw [stub_arcs] at hh
  apply (Real.log_le_log_iff (pow_pos (poly_positive G hp.le) _) (poly_positive H hp.le)).mp
  have ht' := (bi_decomp_iff G hi _ (fun _ _ _ => trivial)).mp hb
  rw [Real.log_pow,(ub_global G hp).2.mpr ht',(ub_global H hp).2.mpr ht,log_bound_eq G hp.le,
    log_bound_eq H hp.le,(iso_zero G).mpr hi,(iso_zero H).mpr hx,hd]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)]

theorem interpSum (A : Finset I) (f g : I → ℝ) {u v : ℝ}
    (hf : ∀ i ∈ A, 0 ≤ f i) (hg : ∀ i ∈ A, 0 ≤ g i)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    (∑ i ∈ A, (f i)^u * (g i)^v) ≤ (∑ i ∈ A, f i)^u * (∑ i ∈ A, g i)^v := by
  rcases hu.eq_or_lt with h|h
  · subst u
    rw [show v=1 by linarith]
    simp
  rcases hv.eq_or_lt with h'|h'
  · subst v
    rw [show u=1 by linarith]
    simp
  have hcon : Real.HolderConjugate u⁻¹ v⁻¹ := Real.holderConjugate_iff.mpr
    ⟨(one_lt_inv₀ h).mpr (by linarith),by simpa using huv⟩
  have h0 := Real.inner_le_Lp_mul_Lq_of_nonneg A hcon
    (f := fun i => (f i)^u) (g := fun i => (g i)^v)
    (fun i hi => Real.rpow_nonneg (hf i hi) _) (fun i hi => Real.rpow_nonneg (hg i hi) _)
  rw [one_div,one_div,inv_inv,inv_inv,
      Finset.sum_congr rfl (fun i hi => Real.rpow_rpow_inv (hf i hi) h.ne'),
      Finset.sum_congr rfl (fun i hi => Real.rpow_rpow_inv (hg i hi) h'.ne')] at h0
  exact h0

theorem cancel_positive_share {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 < r)
    (h : s ≤ s^(1-r)*t^r) : s ≤ t := by
  rcases hs.eq_or_lt with h0|h0
  · exact h0 ▸ ht
  apply (Real.rpow_le_rpow_iff hs ht hr).mp
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos h0 (1-r))
  rw [← Real.rpow_add h0,sub_add_cancel,Real.rpow_one]
  exact h

noncomputable def wordsOn (S : Finset I) (k : ℕ) :=
  Fintype.piFinset (fun _ : Fin k => S)

theorem word_sum (S : Finset I) (k : ℕ) (f : I → ℝ) :
    (∑ i ∈ S, f i)^k = ∑ x ∈ wordsOn S k, ∏ t, f (x t) := by
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,wordsOn] using
    Finset.prod_univ_sum (fun _ : Fin k => S) (fun _ i => f i)

theorem product_power (S : Finset I) (f : I → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (q : ℝ) :
    (∏ i ∈ S, f i)^q = ∏ i ∈ S, (f i)^q := (Real.finsetProd_rpow S f hf q).symm

theorem prod_word_expand (A : Finset I) (B : Finset J) (F : I → J → ℝ) (g : I → ℝ) (k : ℕ) :
    (∑ j ∈ B, (∑ i ∈ A, g i * F i j)^k) =
      ∑ x ∈ wordsOn A k, (∏ t, g (x t)) * ∑ j ∈ B, ∏ t, F (x t) j := by
  simp only [word_sum,Finset.prod_mul_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem holder_nat (B : Finset J) (f g : J → ℝ) (k : ℕ)
    (hf : ∀ j ∈ B, 0 ≤ f j) (hg : ∀ j ∈ B, 0 ≤ g j) :
    (∑ j ∈ B, f j * g j^k) ≤
      (∑ j ∈ B, f j^(k+1))^(1/((k:ℝ)+1)) * (∑ j ∈ B, g j^(k+1))^((k:ℝ)/(k+1)) := by
  have hx : 0 < (k:ℝ)+1 := by positivity
  have h := interpSum B (fun j => f j^(k+1)) (fun j => g j^(k+1))
    (fun j hj => pow_nonneg (hf _ hj) _) (fun j hj => pow_nonneg (hg _ hj) _)
    (show 0 ≤ 1/((k:ℝ)+1) by positivity) (show 0 ≤ (k:ℝ)/(k+1) by positivity)
    (by field_simp;ring)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) h
  rw [← Real.rpow_natCast (f j),← Real.rpow_natCast (g j) (k+1),
    ← Real.rpow_mul (hf _ hj),← Real.rpow_mul (hg _ hj),Nat.cast_add_one,
    mul_div_cancel₀ _ hx.ne',mul_div_cancel₀ _ hx.ne',Real.rpow_one,Real.rpow_natCast]

theorem root_ratio_exp {s : ℝ} (hs : 0 ≤ s) (hq : 1 ≤ q) :
    (s^q)^(1-1/q) = s^(q-1) := by
  have hp := one_pos.trans_le hq
  rw [← Real.rpow_mul hs,show q*(1-1/q)=q-1 by field_simp]

theorem dual_chosen {s : ℝ} (hs : 0 ≤ s) (hq : 1 ≤ q) :
    s^(q-1)*s = s^q := by
  conv_lhs => rhs; rw [← Real.rpow_one s]
  rw [← Real.rpow_add_of_nonneg hs (sub_nonneg.mpr hq) zero_le_one,sub_add_cancel]

theorem mixed_dual (A : Finset I) (B : Finset J) (F : I → J → ℝ) (s : I → ℝ) (k : ℕ)
    (hf : ∀ i ∈ A, ∀ j ∈ B, 0 ≤ F i j) (hs : ∀ i ∈ A, 0 ≤ s i) (hq : 1 ≤ q) :
    (∑ j ∈ B, (∑ i ∈ A, (s i)^(q-1)*F i j)^k) ≤
      ((∑ i ∈ A, (s i)^q)^k)^(1-1/q) *
        (∑ u ∈ wordsOn A k, (∑ j ∈ B, ∏ t, F (u t) j)^q)^(1/q) := by
  have hp := one_pos.trans_le hq
  let x := fun u : Fin k → I => ∏ t, (s (u t))^q
  let y := fun u : Fin k → I => ∑ j ∈ B, ∏ t, F (u t) j
  have ha (u) (hu : u ∈ wordsOn A k) (t) := (Fintype.mem_piFinset.mp hu) t
  have hx (u) (hu : u ∈ wordsOn A k) : 0 ≤ x u :=
    prod_nonneg (fun t _ => Real.rpow_nonneg (hs _ (ha _ hu t)) _)
  have hy (u) (hu : u ∈ wordsOn A k) : 0 ≤ y u :=
    sum_nonneg (fun j hj => prod_nonneg fun t _ => hf _ (ha _ hu t) j hj)
  rw [prod_word_expand,word_sum A k (fun i => s i ^q)]
  have hr : 0 ≤ 1-1/q := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have h := interpSum (wordsOn A k) x (fun u => y u ^ q) hx
    (fun u hu => Real.rpow_nonneg (hy _ hu) _) hr (show 0 ≤ 1/q by positivity) (by ring)
  refine le_trans (le_of_eq (sum_congr rfl fun u hu => ?_)) h
  rw [one_div q,Real.rpow_rpow_inv (hy _ hu) hp.ne']
  refine congrArg₂ (· * ·) ?_ rfl
  unfold x
  rw [product_power _ _ (fun t _ => Real.rpow_nonneg (hs _ (ha _ hu t)) _)]
  apply Finset.prod_congr rfl
  intro t _
  rw [← one_div,root_ratio_exp (hs _ (ha _ hu t)) hq]

theorem mixed_algebra {s m b : ℝ} (k : ℕ) (hs : 0 ≤ s) (hm : 0 ≤ m) (hb : 0 ≤ b) (hq : 1 ≤ q)
    (h : s ≤ ((s^(k+1))^(1-1/q)*m^(1/q))^(1/((k:ℝ)+1))*b^((k:ℝ)/(k+1))) :
    s ≤ m^(1/((k:ℝ)+1))*b^(q*((k:ℝ)/(k+1))) := by
  have hp := one_pos.trans_le hq
  have ht : (0:ℝ) < (k:ℝ)+1 := by positivity
  apply cancel_positive_share hs (by positivity) (show 0 < 1/q by positivity)
  refine h.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hm _) (Real.rpow_nonneg hb _),
    ← Real.rpow_natCast s, Nat.cast_add_one,
    ← Real.rpow_mul hs,← Real.rpow_mul hs,← Real.rpow_mul hm,← Real.rpow_mul hm,
    ← Real.rpow_mul hb,mul_comm (1/q),mul_assoc,
    show ((k:ℝ)+1)*(1-1/q)*(1/(k+1)) = 1-1/q by field_simp,
    show q*((k:ℝ)/(k+1))*(1/q) = (k:ℝ)/(k+1) by field_simp]

theorem mixed_local (A : Finset I) (B : Finset J) (F : I → J → ℝ) (z : J → ℝ) (k : ℕ)
    (hf : ∀ i ∈ A, ∀ j ∈ B, 0 ≤ F i j) (hz : ∀ j ∈ B, 0 ≤ z j) (hq : 1 ≤ q) :
    (∑ i ∈ A, (∑ j ∈ B, F i j * z j^k)^q) ≤
      (∑ u ∈ wordsOn A (k+1), (∑ j ∈ B, ∏ t, F (u t) j)^q)^(1/((k:ℝ)+1)) *
      (∑ j ∈ B, z j^(k+1))^(q*((k:ℝ)/(k+1))) := by
  let s := fun i => ∑ j ∈ B, F i j * z j^k
  let y := fun j => ∑ i ∈ A, (s i)^(q-1)*F i j
  have hs (i) (hi : i ∈ A) : 0 ≤ s i :=
    sum_nonneg (fun j hj => mul_nonneg (hf i hi j hj) (pow_nonneg (hz j hj) _))
  have hy (j) (hj : j ∈ B) : 0 ≤ y j :=
    sum_nonneg (fun i hi => mul_nonneg (Real.rpow_nonneg (hs i hi) _) (hf i hi j hj))
  have h1 : (∑ i ∈ A, (s i)^q) = ∑ j ∈ B, y j * z j^k := by
    rw [Finset.sum_congr rfl (fun i hi => (dual_chosen (hs i hi) hq).symm)]
    unfold y
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm (s := B)]
    exact sum_congr rfl fun i _ => Finset.mul_sum B (fun j => F i j*z j^k) _
  have h2 : 0 ≤ ∑ u ∈ wordsOn A (k+1), (∑ j ∈ B, ∏ t, F (u t) j)^q :=
    sum_nonneg fun _ hu => Real.rpow_nonneg
      (sum_nonneg fun j hj => prod_nonneg fun t _ =>
        hf _ (Fintype.mem_piFinset.mp hu t) j hj) _
  have h3 : 0 ≤ ∑ j ∈ B, z j^(k+1) := sum_nonneg (fun j hj => pow_nonneg (hz _ hj) _)
  refine mixed_algebra k (sum_nonneg (fun i hi => Real.rpow_nonneg (hs _ hi) _)) h2 h3 hq ?_
  refine (h1.trans_le (holder_nat B y z k hy hz)).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (sum_nonneg fun j hj => pow_nonneg (hy j hj) _) (mixed_dual A B F s _ hf hs hq)
    (by positivity)) (Real.rpow_nonneg h3 _)

variable {C : Type}

noncomputable def bitH (H : C → C → Prop) (x y : C) : ℝ := if H x y then 1 else 0

noncomputable def keep (H : C → C → Prop) (B : Finset C) (x : C) := B.filter (H x)

noncomputable def linkWord (H : C → C → Prop) {c : ℕ} (x : C) (v : Fin c → C) :=
  ∏ i, bitH H x (v i)

noncomputable def available (H : C → C → Prop) (B : Finset C) {a : ℕ} (v : Fin a → C) :=
  ∑ y ∈ B, linkWord H y v

noncomputable def listK (H : C → C → Prop) (A B : Finset C) (a b : ℕ) :=
  ∑ v ∈ wordsOn A a, available H B v ^ b

theorem bit_nonneg (H : C → C → Prop) (x y : C) : 0 ≤ bitH H x y := by
  unfold bitH
  split <;> norm_num

theorem link_nonneg (H : C → C → Prop) {k : ℕ} (x : C) (v : Fin k → C) :
    0 ≤ linkWord H x v := prod_nonneg fun _ _ => bit_nonneg H _ _

theorem available_nonneg (H : C → C → Prop) (B : Finset C) {a : ℕ} (v : Fin a → C) :
    0 ≤ available H B v := sum_nonneg fun _ _ => link_nonneg _ _ _

theorem listK_nonneg (H : C → C → Prop) (A B : Finset C) (a b : ℕ) :
    0 ≤ listK H A B a b := sum_nonneg fun _ _ => pow_nonneg (available_nonneg _ _ _) _

theorem link_iff (H : C → C → Prop) {k : ℕ} (x : C) (v : Fin k → C) :
    linkWord H x v = if ∀ i, H x (v i) then 1 else 0 := by
  simp only [linkWord,bitH,Finset.prod_boole,Finset.mem_univ,forall_const]

theorem available_count (H : C → C → Prop) (B : Finset C) {a : ℕ} (v : Fin a → C) :
    available H B v = ((B.filter (fun y => ∀ i, H y (v i))).card:ℝ) := by
  simp only [available,link_iff,Finset.sum_boole]

theorem listK_expand (H : C → C → Prop) (A B : Finset C) (a b : ℕ) :
    listK H A B a b =
      ∑ v ∈ wordsOn A a, ∑ u ∈ wordsOn B b, ∏ i, ∏ j, bitH H (u i) (v j) := by
  simp only [listK,available,word_sum,linkWord]

theorem listK_swap {H : C → C → Prop} (hs : Std.Symm H) (A B : Finset C) (a b : ℕ) :
    listK H A B a b = listK H B A b a := by
  rw [listK_expand,listK_expand,Finset.sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [Finset.prod_comm]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  have h (x y) : H x y ↔ H y x := ⟨hs.symm _ _,hs.symm _ _⟩
  rw [bitH,bitH,h]

theorem words_keep (H : C → C → Prop) (B : Finset C) (x : C) (a : ℕ) :
    wordsOn (keep H B x) a = (wordsOn B a).filter (fun v => ∀ i, H x (v i)) := by
  ext v
  simp only [wordsOn,keep,Fintype.mem_piFinset,Finset.mem_filter,forall_and]

theorem listK_keep (H : C → C → Prop) (B T : Finset C) (x : C) (c k : ℕ) :
    listK H (keep H B x) T c k =
      ∑ v ∈ wordsOn B c, linkWord H x v * (available H T v)^k := by
  rw [listK,words_keep,Finset.sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [link_iff]
  split <;> simp

theorem common_power {H : C → C → Prop} (hs : Std.Symm H)
    (B : Finset C) {b : ℕ} (u : Fin b → C) (c : ℕ) :
    (∑ v ∈ wordsOn B c, ∏ t, linkWord H (u t) v) = (available H B u)^c := by
  unfold available
  rw [word_sum]
  refine sum_congr rfl fun v _ => ?_
  unfold linkWord
  rw [Finset.prod_comm]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  have h (x y) : H x y ↔ H y x := ⟨hs.symm _ _,hs.symm _ _⟩
  rw [bitH,bitH,h]

theorem listK_single {H : C → C → Prop} (hs : Std.Symm H)
    (A B T : Finset C) (k a c : ℕ) (hc : 0 < c) (hca : c ≤ a) :
    (∑ x ∈ A, (listK H (keep H B x) T c k)^((a:ℝ)/c)) ≤
      (listK H A B (k+1) a)^(1/((k:ℝ)+1)) *
      (listK H B T c (k+1))^(((a:ℝ)/c)*((k:ℝ)/(k+1))) := by
  have hq : 1 ≤ (a:ℝ)/c := (one_le_div (by positivity)).mpr (by exact_mod_cast hca)
  have h := mixed_local A (wordsOn B c) (fun x v => linkWord H x v) (available H T) k
    (fun x _ v _ => link_nonneg H x v) (fun v _ => available_nonneg _ _ v) hq
  have he (u : Fin (k+1) → C) :
      (∑ v ∈ wordsOn B c, ∏ i, linkWord H (u i) v)^((a:ℝ)/c) = available H B u ^ a := by
    rw [common_power hs,← Real.rpow_natCast_mul (available_nonneg H B _),mul_div_cancel₀ _
      (by positivity : (c:ℝ) ≠ 0),Real.rpow_natCast]
  simp only [he] at h
  simp only [listK_keep]
  exact h

theorem listK_star {H : C → C → Prop} (hs : Std.Symm H) (A B : Finset C) (a : ℕ) :
    listK H A B 1 a = ∑ x ∈ A, ((keep H B x).card:ℝ)^a := by
  rw [listK]
  refine Finset.sum_bij' (fun u _ => u 0) (fun x _ (_ : Fin 1) => x) ?_ ?_ ?_ ?_ ?_
  · exact fun u hu => (Fintype.mem_piFinset.mp hu) 0
  · exact fun x hx => Fintype.mem_piFinset.mpr (fun _ => hx)
  · intro u _
    exact funext (fun i => congrArg u (Subsingleton.elim 0 i))
  · exact fun _ _ => rfl
  intro u _
  have he : B.filter (fun y => ∀ i, H y (u i)) = keep H B (u 0) := by
    ext y
    simp only [keep,Finset.mem_filter,Fin.forall_fin_one]
    exact and_congr_right fun _ => ⟨hs.symm _ _,hs.symm _ _⟩
  rw [available_count,he]

theorem words_card (A : Finset I) (k : ℕ) : ((wordsOn A k).card:ℝ) = (A.card:ℝ)^k := by
  simpa using (word_sum A k (fun _ => 1)).symm

theorem nat_mean_power (A : Finset I) (ha : A.Nonempty) (f : I → ℝ)
    (hf : ∀ i ∈ A, 0 ≤ f i) (k : ℕ) :
    ((∑ i ∈ A, f i)/(A.card:ℝ))^k ≤ (∑ i ∈ A, f i^k)/(A.card:ℝ) := by
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
  have he : (∑ _i ∈ A, 1/(A.card:ℝ)) = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
  have h := (convexOn_pow (𝕜 := ℝ) k).map_sum_le
    (w := fun _ => 1/(A.card:ℝ)) (p := f) (fun _ _ => by positivity) he hf
  simpa only [smul_eq_mul,one_div,inv_mul_eq_div,Finset.sum_div] using h

noncomputable def goodRatio (H : C → C → Prop) (B : Finset C) (x : C) :=
  ((keep H B x).card:ℝ)/B.card

theorem goodRatio_nonneg (H : C → C → Prop) (B : Finset C) (x : C) :
    0 ≤ goodRatio H B x := by unfold goodRatio;positivity

theorem weighted_product_lower {H : C → C → Prop} (hs : Std.Symm H) (A B : Finset C)
    (hb : B.Nonempty) (w : C → ℝ) (hw : ∀ x ∈ A, 0 ≤ w x) (k : ℕ) (hq : 1 ≤ q) :
    (∑ x ∈ A, w x * (goodRatio H B x)^q)^k ≤
      ∑ u ∈ wordsOn A k, (∏ t, w (u t)) * (available H B u/(B.card:ℝ))^q := by
  let v := goodRatio H B
  let g := fun x => w x * (v x)^(q-1)
  let z := fun y => ∑ x ∈ A, g x * bitH H x y
  let F := fun u : Fin k → C => (∏ t, w (u t)) * (available H B u/(B.card:ℝ))^q
  let U := ∑ x ∈ A, w x * (v x)^q
  have hp := one_pos.trans_le hq
  have hv (x) : 0 ≤ v x := goodRatio_nonneg H B x
  have hg (x) (hx : x ∈ A) : 0 ≤ g x := mul_nonneg (hw _ hx) (Real.rpow_nonneg (hv _) _)
  have hz (y) (_ : y ∈ B) : 0 ≤ z y := Finset.sum_nonneg (fun x hx =>
    mul_nonneg (hg _ hx) (bit_nonneg _ _ _))
  have hz' : (∑ y ∈ B, z y) / (B.card:ℝ) = U := by
    unfold z U
    rw [Finset.sum_comm,Finset.sum_div]
    refine sum_congr rfl fun x _ => ?_
    have he : (∑ y ∈ B, bitH H x y)/(B.card:ℝ) = v x := by
      rw [show v x = goodRatio H B x from rfl,goodRatio,keep,← Finset.sum_boole]
      rfl
    rw [← Finset.mul_sum,mul_div_assoc,he]
    unfold g
    rw [mul_assoc,dual_chosen (hv x) hq]
  have hz'' : (∑ y ∈ B, (z y)^k)/(B.card:ℝ) =
      ∑ u ∈ wordsOn A k, (∏ t, g (u t)) * (available H B u/(B.card:ℝ)) := by
    unfold z
    rw [prod_word_expand,Finset.sum_div]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_div_assoc]
    exact congrArg₂ (· * ·) rfl (congrArg (fun s : ℝ => s/(B.card:ℝ)) (sum_congr rfl fun y _ =>
      prod_congr rfl fun t _ => by
        have hh (x y) : H x y ↔ H y x := ⟨hs.symm _ _,hs.symm _ _⟩
        rw [bitH,bitH,hh]))
  have hl := nat_mean_power B hb z hz k
  rw [hz',hz''] at hl
  let A1 := fun u : Fin k → C => ∏ t, (w (u t) * (v (u t))^q)
  have hA (u) (hu : u ∈ wordsOn A k) (t) := hw _ (Fintype.mem_piFinset.mp hu t)
  have h1 (u) (hu : u ∈ wordsOn A k) : 0 ≤ ∏ t, w (u t) := prod_nonneg fun t _ => hA u hu t
  have h2 (u : Fin k → C) : 0 ≤ available H B u/(B.card:ℝ) :=
    div_nonneg (available_nonneg _ _ _) (by positivity)
  have h3 (u) (hu : u ∈ wordsOn A k) : 0 ≤ A1 u :=
    prod_nonneg fun t _ => mul_nonneg (hA _ hu t) (Real.rpow_nonneg (hv _) _)
  have h4 (u) (hu : u ∈ wordsOn A k) : 0 ≤ F u :=
    mul_nonneg (h1 u hu) (Real.rpow_nonneg (h2 u) _)
  have hu0 : 0 ≤ U := sum_nonneg fun x hx => mul_nonneg (hw x hx) (Real.rpow_nonneg (hv _) _)
  apply cancel_positive_share (pow_nonneg hu0 k) (sum_nonneg h4) (show 0 < 1/q by positivity)
  have hr : 0 ≤ 1-1/q := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have h := interpSum (wordsOn A k) A1 F h3 h4 hr (show 0 ≤ 1/q by positivity) (by ring)
  have hu' : U^k = ∑ u ∈ wordsOn A k, A1 u := word_sum A k _
  rw [← hu'] at h
  refine hl.trans (le_trans (le_of_eq (sum_congr rfl fun u hu => ?_)) h)
  unfold A1 F g
  have hu1 : 0 ≤ ∏ t, (v (u t))^q := prod_nonneg fun _ _ => Real.rpow_nonneg (hv _) _
  have hu2 : 0 ≤ available H B u/(B.card:ℝ) := h2 _
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Real.mul_rpow (h1 _ hu) hu1,
    Real.mul_rpow (h1 _ hu) (Real.rpow_nonneg hu2 q),mul_mul_mul_comm,
    ← Real.rpow_add_of_nonneg (h1 _ hu) hr (by positivity),sub_add_cancel,Real.rpow_one,
    one_div q,Real.rpow_rpow_inv hu2 hp.ne',← mul_assoc]
  rw [product_power _ _ (fun _ _ => Real.rpow_nonneg (hv _) _)]
  simp only [← one_div,root_ratio_exp (hv _) hq]

def properH (x y : C) : Prop := x ≠ y

theorem proper_sym : Std.Symm (properH (C := C)) := ⟨fun _ _ h => Ne.symm h⟩

theorem keep_erase [DecidableEq C] (B : Finset C) (x : C) :
    keep properH B x = B.erase x := by
  ext i
  simp only [keep,properH,Finset.mem_filter,Finset.mem_erase]
  exact ⟨fun h => ⟨Ne.symm h.2,h.1⟩,fun h => ⟨h.2,Ne.symm h.1⟩⟩

theorem reduced_available (B : Finset C) (hb : B.Nonempty) (x : C)
    {s : ℕ} (u : Fin s → C) (hu : ∀ i, x ≠ u i) :
    available properH (keep properH B x) u ≤ goodRatio properH B x * available properH B u := by
  let U := B.filter (fun y => ∀ i, properH y (u i))
  have hB : 0 < (B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hb
  rw [goodRatio,available_count,available_count,keep_erase,Finset.filter_erase]
  change ((U.erase x).card:ℝ) ≤ ((B.erase x).card:ℝ)/B.card*U.card
  by_cases hx : x ∈ B
  · have hx' : x ∈ U := Finset.mem_filter.mpr ⟨hx,hu⟩
    have hU : 1 ≤ U.card := Finset.card_pos.mpr ⟨x,hx'⟩
    have ht : (U.card:ℝ) ≤ B.card := by exact_mod_cast (Finset.card_filter_le B _)
    rw [Finset.card_erase_of_mem hx,Finset.card_erase_of_mem hx',Nat.cast_sub hU,
      Nat.cast_sub (Finset.card_pos.mpr hb),Nat.cast_one,div_mul_eq_mul_div,le_div_iff₀ hB]
    nlinarith
  have hx' : x ∉ U := fun h => hx (Finset.mem_filter.mp h).1
  rw [Finset.erase_eq_of_notMem hx',Finset.erase_eq_of_notMem hx,div_self hB.ne',one_mul]

theorem listK_interpolate {H : C → C → Prop} (hs : Std.Symm H)
    (B T : Finset C) (s r : ℕ) :
    listK H B T s r ≤ (listK H B T (s+1) r)^((s:ℝ)/(s+1)) *
      ((T.card:ℝ)^r)^(1/((s:ℝ)+1)) := by
  rw [listK_swap hs B T s r,listK_swap hs B T (s+1) r]
  have h := holder_nat (wordsOn T r) (fun _ => 1) (available H B) s
    (fun _ _ => zero_le_one) (fun _ _ => available_nonneg _ _ _)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,words_card] at h
  rw [mul_comm]
  exact h

theorem color_point (B T : Finset C) (ht : T.Nonempty) (x : C) (s r : ℕ) :
    listK properH (keep properH B x) (keep properH T x) s r ≤
      goodRatio properH T x ^ r * ((listK properH (keep properH B x) T (s+1) r)^((s:ℝ)/(s+1)) *
      ((T.card:ℝ)^r)^(1/((s:ℝ)+1))) := by
  have hp := goodRatio_nonneg properH T x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (listK_interpolate proper_sym (keep properH B x) T s r) (pow_nonneg hp r))
  rw [listK,listK,Finset.mul_sum]
  refine sum_le_sum fun u hu => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (available_nonneg _ _ _) (reduced_available T ht x u
    (fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu i)).2)) r

theorem color_tensor (A B T : Finset C) (ht : T.Nonempty) (s r : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hq : 1 ≤ (r:ℝ)*u) :
    (∑ x ∈ A, (listK properH (keep properH B x) (keep properH T x) s r)^u)^(s+1) ≤
      ∑ z ∈ wordsOn A (s+1),
        (∏ i, (listK properH (keep properH B (z i)) T (s+1) r)^(((s:ℝ)/(s+1))*u)) *
          (available properH T z)^((r:ℝ)*u) := by
  let t := (r:ℝ)*u
  let m := (T.card:ℝ)
  let v := goodRatio properH T
  let M := fun x => listK properH (keep properH B x) T (s+1) r
  let L := fun x => listK properH (keep properH B x) (keep properH T x) s r
  let w := fun x => (M x)^(((s:ℝ)/(s+1))*u)
  have hm : 0 < m := by unfold m;exact_mod_cast Finset.card_pos.mpr ht
  have hc : 0 < (s:ℝ)+1 := by positivity
  have hw (x) (_ : x ∈ A) : 0 ≤ w x := Real.rpow_nonneg (listK_nonneg _ _ _ _ _) _
  have hM (x) : 0 ≤ M x := listK_nonneg _ _ _ _ _
  have hv (x) : 0 ≤ v x := goodRatio_nonneg _ _ _
  have hx (x) (_ : x ∈ A) : (L x)^u ≤ m^(t/((s:ℝ)+1)) * (w x * (v x)^t) := by
    refine (Real.rpow_le_rpow (listK_nonneg _ _ _ _ _) (color_point B T ht x s r) hu).trans_eq ?_
    change ((v x)^r * ((M x)^((s:ℝ)/(s+1)) * (m^r)^(1/((s:ℝ)+1))))^u = _
    rw [Real.mul_rpow (pow_nonneg (hv _) _) (mul_nonneg (Real.rpow_nonneg (hM _) _) (by positivity)),
      Real.mul_rpow (Real.rpow_nonneg (hM _) _) (by positivity),
      ← Real.rpow_natCast_mul (hv _),← Real.rpow_mul (hM _),
      ← Real.rpow_natCast_mul hm.le,← Real.rpow_mul hm.le,
      show (r:ℝ)*(1/((s:ℝ)+1))*u=t/((s:ℝ)+1) by unfold t;ring]
    unfold w t
    ring
  have hh := Finset.sum_le_sum hx
  rw [← Finset.mul_sum] at hh
  have hs : 0 ≤ ∑ x ∈ A, (L x)^u := sum_nonneg fun _ _ =>
    Real.rpow_nonneg (listK_nonneg _ _ _ _ _) _
  have he : (m^(t/((s:ℝ)+1)))^(s+1) = m^t := by
    rw [← Real.rpow_mul_natCast hm.le,Nat.cast_add_one,div_mul_cancel₀ _ hc.ne']
  refine (pow_le_pow_left₀ hs hh (s+1)).trans ?_
  rw [mul_pow,he]
  refine (mul_le_mul_of_nonneg_left (weighted_product_lower proper_sym A T ht w hw (s+1) hq)
    (Real.rpow_nonneg hm.le _)).trans_eq ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Real.div_rpow (available_nonneg _ _ _) hm.le,mul_left_comm,mul_div_cancel₀ _
    (Real.rpow_pos_of_pos hm _).ne']

theorem color_join (A T : Finset C) (M : C → ℝ) (hM : ∀ x, 0 ≤ M x)
    (a r s : ℕ) (hr : 0 < r) :
    (∑ z ∈ wordsOn A (s+1),
        (∏ i, (M (z i))^(((s:ℝ)/(s+1))*((a:ℝ)/(r+s)))) *
          (available properH T z)^((r:ℝ)*((a:ℝ)/(r+s)))) ≤
      ((∑ x ∈ A, (M x)^((a:ℝ)/(s+1)))^(s+1))^((s:ℝ)/(r+s)) *
      (listK properH A T (s+1) a)^((r:ℝ)/(r+s)) := by
  have hr' : 0 < (r:ℝ)+s := by positivity
  let g := fun z : Fin (s+1) → C => ∏ i, M (z i)^((a:ℝ)/(s+1))
  let f := fun z : Fin (s+1) → C => available properH T z ^ a
  have hg (z) (_ : z ∈ wordsOn A (s+1)) : 0 ≤ g z :=
    prod_nonneg fun _ _ => Real.rpow_nonneg (hM _) _
  have hf (z) (_ : z ∈ wordsOn A (s+1)) : 0 ≤ f z :=
    pow_nonneg (available_nonneg _ _ _) _
  rw [word_sum A (s+1) (fun x => M x ^ ((a:ℝ)/(s+1)))]
  have h := interpSum (wordsOn A (s+1)) g f hg hf (show 0 ≤ (s:ℝ)/(r+s) by positivity)
    (show 0 ≤ (r:ℝ)/(r+s) by positivity) (by field_simp;ring)
  refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) h
  unfold g f
  rw [product_power _ _ (fun i _ => Real.rpow_nonneg (hM _) _),
    ← Real.rpow_natCast_mul (available_nonneg _ _ _),
    show (a:ℝ)*(r/(r+(s:ℝ))) = (r:ℝ)*(a/(r+s)) by ring]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) rfl
  rw [← Real.rpow_mul (hM _)]
  congr 1
  ring

theorem color_local (A B T : Finset C) (a r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hh : s+1 ≤ a) :
    (∑ x ∈ A, (listK properH (keep properH B x) (keep properH T x) s r)^((a:ℝ)/(r+s))) ≤
    (listK properH B T (s+1) (r+1))^((a:ℝ)*r*s/((r+s:ℝ)*(r+1)*(s+1))) *
    ((listK properH A B (r+1) a)^((s:ℝ)/((r+1:ℝ)*(r+s))) *
    (listK properH A T (s+1) a)^((r:ℝ)/((s+1:ℝ)*(r+s)))) := by
  let M := fun x => listK properH (keep properH B x) T (s+1) r
  let L := fun x => listK properH (keep properH B x) (keep properH T x) s r
  let S := ∑ x ∈ A, (L x)^((a:ℝ)/(r+s))
  let X := listK properH B T (s+1) (r+1)
  let Y := listK properH A B (r+1) a
  let Z := listK properH A T (s+1) a
  have hX : 0 ≤ X := listK_nonneg _ _ _ _ _
  have hY : 0 ≤ Y := listK_nonneg _ _ _ _ _
  have hZ : 0 ≤ Z := listK_nonneg _ _ _ _ _
  have h0 : 0 ≤ S := sum_nonneg fun _ _ => Real.rpow_nonneg (listK_nonneg _ _ _ _ _) _
  have ha := Nat.zero_lt_of_lt hh
  have hu : 0 < (a:ℝ)/(r+s) := by positivity
  have hnn : 0 ≤ X^((a:ℝ)*r*s/((r+s:ℝ)*(r+1)*(s+1))) *
      (Y^((s:ℝ)/((r+1:ℝ)*(r+s))) * Z^((r:ℝ)/((s+1:ℝ)*(r+s)))) := by positivity
  rcases T.eq_empty_or_nonempty with ht|ht
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)) hnn
    rw [ht]
    simp [keep,listK,available,zero_pow hr.ne',Real.zero_rpow hu.ne']
  have hq : 1 ≤ (r:ℝ)*(a/(r+s:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hx : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    have hy : (s:ℝ)+1 ≤ a := by exact_mod_cast hh
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hM (x) : 0 ≤ M x := listK_nonneg _ _ _ _ _
  have hb := (color_tensor A B T ht s r hu.le hq).trans (color_join A T M hM a r s hr)
  have h1 := listK_single proper_sym A B T r a (s+1) (Nat.succ_pos s) hh
  simp only [Nat.cast_add_one] at h1
  have h2 : 0 ≤ ∑ x ∈ A, (M x)^((a:ℝ)/(s+1)) :=
    sum_nonneg (fun x _ => Real.rpow_nonneg (hM x) _)
  apply (pow_le_pow_iff_left₀ h0 hnn (Nat.succ_ne_zero s)).mp
  refine hb.trans ((mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (pow_nonneg h2 (s+1)) (pow_le_pow_left₀ h2 h1 (s+1))
      (show 0 ≤ (s:ℝ)/(r+s) by positivity))
        (Real.rpow_nonneg hZ ((r:ℝ)/(r+s)))).trans_eq ?_)
  change ((Y^(1/((r:ℝ)+1))*X^((a:ℝ)/(s+1)*(r/(r+1:ℝ))))^(s+1))^((s:ℝ)/(r+s)) *
    Z^((r:ℝ)/(r+s)) = (X^((a:ℝ)*r*s/((r+s:ℝ)*(r+1)*(s+1))) *
      (Y^((s:ℝ)/((r+1:ℝ)*(r+s))) * Z^((r:ℝ)/((s+1:ℝ)*(r+s)))))^(s+1)
  rw [← Real.rpow_natCast_mul (by positivity),Nat.cast_add_one,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hY,← Real.rpow_mul hX,mul_comm (Y^_),mul_assoc,
    mul_pow,mul_pow,← Real.rpow_mul_natCast hX,← Real.rpow_mul_natCast hY,← Real.rpow_mul_natCast hZ,
    Nat.cast_add_one]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_) <;> congr 1 <;> field_simp

structure budget (A : Finset C) (f : C → ℝ) (q cap : ℝ) : Prop where
  qnn : 0 ≤ q
  cnn : 0 ≤ cap
  nn : ∀ x ∈ A, 0 ≤ f x
  zero : q = 0 → ∀ x ∈ A, f x ≤ cap
  pos : 0 < q → (∑ x ∈ A, f x ^ (1/q)) ^ q ≤ cap

theorem budget_const (A : Finset C) {c : ℝ} (hc : 0 ≤ c) :
    budget A (fun _ => c) 0 c :=
  ⟨le_rfl,hc,fun _ _ => hc,fun _ _ _ => le_rfl,fun h => (lt_irrefl _ h).elim⟩

theorem budget_zmul {A : Finset C} {f g : C → ℝ} {r c d : ℝ}
    (hf : budget A f 0 c) (hg : budget A g r d) :
    budget A (fun x => f x * g x) r (c*d) := by
  have h0 : 0 ≤ c := hf.cnn
  refine ⟨hg.qnn,mul_nonneg h0 hg.cnn,fun x hx => mul_nonneg (hf.nn x hx) (hg.nn x hx),
    fun he x hx => mul_le_mul (hf.zero rfl x hx) (hg.zero he x hx) (hg.nn x hx) h0,?_⟩
  intro hr
  have h1 : 0 ≤ 1/r := by positivity
  calc
    _ ≤ (∑ x ∈ A, (c*g x) ^ (1/r)) ^ r := by
      apply Real.rpow_le_rpow _ _ hr.le
      · exact sum_nonneg fun x hx => Real.rpow_nonneg (mul_nonneg (hf.nn x hx) (hg.nn x hx)) _
      refine sum_le_sum fun x hx => Real.rpow_le_rpow (mul_nonneg (hf.nn x hx) (hg.nn x hx))
        (mul_le_mul_of_nonneg_right (hf.zero rfl x hx) (hg.nn x hx)) h1
    _ = c * (∑ x ∈ A, g x ^ (1/r))^r := by
      rw [sum_congr rfl (fun x hx => Real.mul_rpow h0 (hg.nn x hx) (z:=1/r)),← Finset.mul_sum,
        Real.mul_rpow (by positivity) (sum_nonneg fun x hx => Real.rpow_nonneg (hg.nn x hx) _),
        ← Real.rpow_mul h0,one_div_mul_cancel hr.ne',Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg.pos hr) h0

theorem budget_mul {A : Finset C} {f g : C → ℝ} {q r c d : ℝ}
    (hf : budget A f q c) (hg : budget A g r d) :
    budget A (fun x => f x * g x) (q+r) (c*d) := by
  rcases hf.qnn.eq_or_lt with he | hq
  · subst q
    rw [zero_add]
    exact budget_zmul hf hg
  rcases hg.qnn.eq_or_lt with he | hr
  · subst r
    rw [add_zero,mul_comm c,show (fun x => f x * g x) = (fun x => g x * f x) from
      funext fun _ => mul_comm _ _]
    exact budget_zmul hg hf
  have ht := add_pos hq hr
  have h0 x hx := mul_nonneg (hf.nn x hx) (hg.nn x hx)
  refine ⟨ht.le,mul_nonneg hf.cnn hg.cnn,h0,fun he => (ht.ne' he).elim,fun _ => ?_⟩
  let F := fun x => f x ^ (1/q)
  let P := fun x => g x ^ (1/r)
  have hF x hx : 0 ≤ F x := Real.rpow_nonneg (hf.nn x hx) _
  have hP x hx : 0 ≤ P x := Real.rpow_nonneg (hg.nn x hx) _
  have hn := interpSum A F P hF hP (show 0 ≤ q/(q+r) by positivity)
    (show 0 ≤ r/(q+r) by positivity) (by rw [← add_div,div_self ht.ne'])
  have he : ∀ x ∈ A, (f x * g x)^(1/(q+r)) = F x^(q/(q+r))*P x^(r/(q+r)) := by
    intro x hx
    dsimp [F,P]
    rw [Real.mul_rpow (hf.nn x hx) (hg.nn x hx),← Real.rpow_mul (hf.nn x hx),
      ← Real.rpow_mul (hg.nn x hx),← mul_div_assoc,← mul_div_assoc,
      one_div_mul_cancel hq.ne',one_div_mul_cancel hr.ne']
  have hsum := (sum_congr rfl he).trans_le hn
  have hF0 := sum_nonneg hF
  have hP0 := sum_nonneg hP
  have h := Real.rpow_le_rpow (sum_nonneg (fun x hx => Real.rpow_nonneg (h0 x hx) _)) hsum ht.le
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hF0,← Real.rpow_mul hP0,
    div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ ht.ne'] at h
  exact h.trans (mul_le_mul (hf.pos hq) (hg.pos hr) (Real.rpow_nonneg hP0 _) hf.cnn)

theorem budget_prod (A : Finset C) (S : Finset I) (f : I → C → ℝ) (q c : I → ℝ)
    (h : ∀ i ∈ S, budget A (f i) (q i) (c i)) :
    budget A (fun x => ∏ i ∈ S, f i x) (∑ i ∈ S, q i) (∏ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simpa using budget_const A (show (0:ℝ) ≤ 1 by norm_num)
  | @insert i S hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact budget_mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

noncomputable def kFactor (H : C → C → Prop) (A B : Finset C) (d e : ℕ) :=
  listK H A B e d ^ (1/((d:ℝ)*e))

theorem kFactor_nonneg (H : C → C → Prop) (A B : Finset C) (d e : ℕ) :
    0 ≤ kFactor H A B d e :=
  Real.rpow_nonneg (listK_nonneg _ _ _ _ _) _

theorem kFactor_swap {H : C → C → Prop} (hs : Std.Symm H) (A B : Finset C) (d e : ℕ) :
    kFactor H A B d e = kFactor H B A e d := by
  rw [kFactor,kFactor,listK_swap hs,mul_comm (d:ℝ)]

theorem budget_star {H : C → C → Prop} (hs : Std.Symm H) (A B : Finset C)
    (a : ℕ) (ha : 0 < a) :
    budget A (fun x => ((keep H B x).card:ℝ)) (1/(a:ℝ)) (kFactor H A B a 1) := by
  have hp : 0 < 1/(a:ℝ) := by positivity
  refine ⟨hp.le,kFactor_nonneg _ _ _ _ _,fun _ _ => by positivity,
    fun he => (hp.ne' he).elim,fun _ => ?_⟩
  simp [kFactor,listK_star hs]

theorem budget_single {H : C → C → Prop} (hs : Std.Symm H) (A B T : Finset C)
    (a r c : ℕ) (hr : 0 < r) (hc : 0 < c) (hca : c ≤ a) :
    budget A (fun x => kFactor H (keep H B x) T r c) (1/(r:ℝ)/a)
      (kFactor H B T (r+1) c * (kFactor H A B a (r+1))^(1/(r:ℝ))) := by
  have ha := hc.trans_le hca
  have hp : 0 < 1/(r:ℝ)/a := by positivity
  have hX := listK_nonneg H B T c (r+1)
  have hY := listK_nonneg H A B (r+1) a
  refine ⟨hp.le,mul_nonneg (kFactor_nonneg _ _ _ _ _) (Real.rpow_nonneg (kFactor_nonneg _ _ _ _ _) _),
    fun _ _ => kFactor_nonneg _ _ _ _ _,fun he => (hp.ne' he).elim,fun _ => ?_⟩
  have he (x : C) : (kFactor H (keep H B x) T r c)^(1/(1/(r:ℝ)/a)) =
      (listK H (keep H B x) T c r)^((a:ℝ)/c) := by
    rw [kFactor,← Real.rpow_mul (listK_nonneg _ _ _ _ _)]
    congr 1
    field_simp
  simp only [he]
  apply (Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (listK_nonneg _ _ _ _ _) _)
    (listK_single hs A B T r a c hc hca) hp.le).trans_eq
  rw [Real.mul_rpow (by positivity) (by positivity),mul_comm,← Real.rpow_mul hX,← Real.rpow_mul hY,
    kFactor,kFactor,← Real.rpow_mul hY,Nat.cast_add_one]
  refine congrArg₂ (· * ·) ?_ ?_ <;> congr 1 <;> field_simp

theorem budget_both (A B T : Finset C) (a r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hh : s+1 ≤ a) :
    budget A (fun x => kFactor properH (keep properH B x) (keep properH T x) r s)
      (1/(r:ℝ)/a + 1/(s:ℝ)/a)
      (kFactor properH B T (r+1) (s+1) *
        (kFactor properH A B a (r+1)^(1/(r:ℝ)) * kFactor properH A T a (s+1)^(1/(s:ℝ)))) := by
  have ha := (Nat.succ_pos s).trans_le hh
  have hp : 0 < 1/(r:ℝ)/a + 1/(s:ℝ)/a := by positivity
  have hX := listK_nonneg properH B T (s+1) (r+1)
  have hY := listK_nonneg properH A B (r+1) a
  have hZ := listK_nonneg properH A T (s+1) a
  refine ⟨hp.le,mul_nonneg (kFactor_nonneg _ _ _ _ _) (mul_nonneg
    (Real.rpow_nonneg (kFactor_nonneg _ _ _ _ _) _) (Real.rpow_nonneg (kFactor_nonneg _ _ _ _ _) _)),
    fun _ _ => kFactor_nonneg _ _ _ _ _,fun he => (hp.ne' he).elim,fun _ => ?_⟩
  have he (x : C) : (kFactor properH (keep properH B x) (keep properH T x) r s)^
      (1/(1/(r:ℝ)/a + 1/(s:ℝ)/a)) =
      (listK properH (keep properH B x) (keep properH T x) s r)^((a:ℝ)/(r+s)) := by
    rw [kFactor,← Real.rpow_mul (listK_nonneg _ _ _ _ _)]
    congr 1
    field_simp
    ring
  simp only [he]
  apply (Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (listK_nonneg _ _ _ _ _) _)
    (color_local A B T a r s hr hs hh) hp.le).trans_eq
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hX,← Real.rpow_mul hY,← Real.rpow_mul hZ,
    kFactor,kFactor,kFactor,← Real.rpow_mul hY,← Real.rpow_mul hZ,
    Nat.cast_add_one,Nat.cast_add_one]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_) <;> congr 1 <;> field_simp <;> ring

omit [DecidableEq V] in
theorem budget_edges (A : Finset C) (S : Finset V) (f : V → V → C → ℝ) (q c : V → V → ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → budget A (f i j) (q i j) (c i j)) :
    budget A (fun x => onEdges G S fun i j => f i j x) (sumEdges G S q) (onEdges G S c) := by
  refine budget_prod A S (fun i x => ∏ j ∈ (nb G S i).filter (earlier i), f i j x)
    (fun i => ∑ j ∈ (nb G S i).filter (earlier i), q i j)
    (fun i => ∏ j ∈ (nb G S i).filter (earlier i), c i j) fun i hi =>
      budget_prod A _ (f i) (q i) (c i) fun j hj => ?_
  have hm := (nb_mem G).mp (mem_filter.mp hj).1
  exact h i hi j hm.1 hm.2

omit [DecidableEq V] in
theorem split_prods (S : Finset V) (g : V → V → ℝ) :
    onEdges G S (fun i j => g i j * g j i) = ∏ i ∈ S, ∏ j ∈ nb G S i, g i j := by
  have h : onEdges G S (fun i j => g j i) =
      ∏ i ∈ S, ∏ j ∈ (nb G S i).filter (fun j => ¬ earlier i j), g i j := by
    simp only [onEdges,Finset.prod_filter]
    rw [swap_nb G S S (fun j i => if earlier i j then g j i else 1)]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
    simp only [earlier_rev G ((nb_mem G).mp hj).2]
  have he : onEdges G S (fun i j => g i j * g j i) =
      onEdges G S g * onEdges G S (fun i j => g j i) := by
    simp only [onEdges,Finset.prod_mul_distrib]
  rw [he,h,onEdges,← Finset.prod_mul_distrib]
  exact prod_congr rfl fun i _ => Finset.prod_filter_mul_prod_filter_not _ (earlier i) (g i)

theorem onEdges_erase (S : Finset V) (w : V) (hw : w ∈ S) (z : V → V → ℝ)
    (hs : ∀ i j, z i j = z j i) :
    onEdges G S z = (∏ i ∈ S.erase w, if G.Adj w i then z w i else 1) *
      onEdges G (S.erase w) z := by
  have he : nb G S w = nb G (S.erase w) w := by
    rw [nb_erase,erase_eq_of_notMem (center_out G S w)]
  unfold onEdges
  rw [← mul_prod_erase _ _ hw,he,Finset.prod_filter,nb,Finset.prod_filter,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [nb_erase,filter_erase]
  by_cases ha : G.Adj w i
  · simp only [ite_eq_left ha]
    by_cases hh : earlier w i
    · have hn : w ∉ (nb G S i).filter (earlier i) := fun h =>
        ((earlier_rev G ha).mpr (mem_filter.mp h).2) hh
      rw [ite_eq_left hh,erase_eq_of_notMem hn]
    · have hm : w ∈ (nb G S i).filter (earlier i) :=
        mem_filter.mpr ⟨(nb_mem G).mpr ⟨hw,ha.symm⟩,(earlier_rev G ha).mp hh⟩
      rw [ite_eq_right hh,one_mul,hs w i,mul_prod_erase _ _ hm]
  · have hn : w ∉ (nb G S i).filter (earlier i) := fun h =>
      ha ((nb_mem G).mp (mem_filter.mp h).1).2.symm
    simp only [ite_eq_right ha,erase_eq_of_notMem hn]

def triangleFree := ∀ w i j, G.Adj w i → G.Adj w j → ¬ G.Adj i j

noncomputable def redLists (H : C → C → Prop) (L : V → Finset C) (w : V) (x : C) (i : V) :=
  if G.Adj w i then keep H (L i) x else L i

noncomputable def homEdge (S : Finset V) (H : C → C → Prop) (L : V → Finset C) (i j : V) :=
  kFactor H (L i) (L j) (deg G S i) (deg G S j)

noncomputable def isoTerm (S : Finset V) (L : V → Finset C) (i : V) : ℝ :=
  if deg G S i = 0 then ((L i).card:ℝ) else 1

noncomputable def listUB (S : Finset V) (H : C → C → Prop) (L : V → Finset C) :=
  (∏ i ∈ S, isoTerm G S L i) * onEdges G S (homEdge G S H L)

omit [DecidableEq V] [Fintype V] in
theorem homEdge_sym {H : C → C → Prop} (hs : Std.Symm H)
    (S : Finset V) (L : V → Finset C) (i j : V) :
    homEdge G S H L i j = homEdge G S H L j i :=
  kFactor_swap hs _ _ _ _

noncomputable def port (T : Finset V) (w i : V) : ℝ :=
  if G.Adj w i then 1/(deg G T i:ℝ) else 0

noncomputable def leafQ (S : Finset V) (w i : V) : ℝ :=
  if deg G (S.erase w) i = 0 ∧ G.Adj w i then 1/(deg G S w:ℝ) else 0

noncomputable def leafCap (S : Finset V) (H : C → C → Prop) (L : V → Finset C) (w i : V) : ℝ :=
  if deg G (S.erase w) i = 0 ∧ G.Adj w i then homEdge G S H L w i else isoTerm G S L i

noncomputable def linkCap (S : Finset V) (H : C → C → Prop) (L : V → Finset C) (w i : V) : ℝ :=
  (homEdge G S H L w i) ^ (port G (S.erase w) w i)

omit [Fintype V] in
theorem budget_leaf {H : C → C → Prop} (hs : Std.Symm H) (S : Finset V)
    (L : V → Finset C) (w : V) (hw : w ∈ S) (ha : 0 < deg G S w) (i : V) :
    budget (L w) (fun x => isoTerm G (S.erase w) (redLists G H L w x) i)
      (leafQ G S w i) (leafCap G S H L w i) := by
  unfold isoTerm leafQ leafCap
  by_cases hi : G.Adj w i
  · have hd := deg_erase_adj G hw hi
    by_cases hz : deg G (S.erase w) i = 0
    · simp only [hz,hi,redLists,and_self,ite_true,homEdge,← hd,zero_add]
      exact budget_star hs (L w) (L i) _ ha
    · have hne : deg G S i ≠ 0 := (deg_pos G hw hi.symm).ne'
      simp only [hz,false_and,ite_false,isoTerm,hne]
      exact budget_const _ zero_le_one
  · simp only [hi,and_false,ite_false,deg_erase_ne G hi,redLists,isoTerm]
    exact budget_const _ (by split <;> positivity)

omit [Fintype V] in
theorem budget_internal {H : C → C → Prop} (hs : Std.Symm H)
    (hc : triangleFree G ∨ H = properH) (S : Finset V)
    (L : V → Finset C) (w : V) (hw : maximumAt G S w)
    (i : V) (hi : i ∈ S.erase w) (j : V) (hj : j ∈ S.erase w) (h : G.Adj i j) :
    budget (L w) (fun x => homEdge G (S.erase w) H (redLists G H L w x) i j)
      (port G (S.erase w) w i / deg G S w + port G (S.erase w) w j / deg G S w)
      (homEdge G S H L i j * (linkCap G S H L w i * linkCap G S H L w j)) := by
  have hr := deg_pos G hj h
  have ht := deg_pos G hi h.symm
  have hia := hw.2 i (mem_of_mem_erase hi)
  have hja := hw.2 j (mem_of_mem_erase hj)
  unfold linkCap homEdge redLists port
  by_cases h1 : G.Adj w i
  · have hdi := deg_erase_adj G hw.1 h1
    by_cases h2 : G.Adj w j
    · have hdj := deg_erase_adj G hw.1 h2
      have he := hc.resolve_left (fun hh => hh w i j h1 h2 h)
      subst H
      simp only [h1,h2,ite_true,← hdi,← hdj]
      exact budget_both (L w) (L i) (L j) _ _ _ hr ht (hdj.trans_le hja)
    · have hdj := deg_erase_ne G (S:=S) h2
      simp only [h1,h2,ite_true,ite_false,← hdi,← hdj,Real.rpow_zero,zero_div,mul_one,add_zero]
      exact budget_single hs (L w) (L i) (L j) _ _ _ hr ht (hdj.trans_le hja)
  · have hdi := deg_erase_ne G (S:=S) h1
    by_cases h2 : G.Adj w j
    · have hdj := deg_erase_adj G hw.1 h2
      simp only [h1,h2,ite_true,ite_false,← hdi,← hdj,Real.rpow_zero,zero_div,one_mul,zero_add]
      simp only [kFactor_swap hs (L i)]
      exact budget_single hs (L w) (L j) (L i) _ _ _ ht hr (hdi.trans_le hia)
    · have hdj := deg_erase_ne G (S:=S) h2
      simp only [h1,h2,ite_false,← hdi,← hdj,Real.rpow_zero,zero_div,mul_one,zero_add]
      exact budget_const _ (kFactor_nonneg _ _ _ _ _)

theorem port_total (S : Finset V) (w : V) (ha : 0 < deg G S w) :
    (∑ i ∈ S.erase w, leafQ G S w i) +
      sumEdges G (S.erase w) (fun i j =>
        port G (S.erase w) w i / deg G S w + port G (S.erase w) w j / deg G S w) = 1 := by
  rw [split_edges G _ (fun i _ => port G (S.erase w) w i / deg G S w),← sum_add_distrib]
  calc
    _ = ∑ i ∈ S.erase w, if G.Adj w i then 1/(deg G S w:ℝ) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_const,nsmul_eq_mul,← show deg G (S.erase w) i = (nb G (S.erase w) i).card from rfl]
      unfold leafQ port
      by_cases hi : G.Adj w i
      · by_cases hz : deg G (S.erase w) i = 0
        · simp [hi,hz]
        · simp only [hi,hz,false_and,ite_false,ite_true,zero_add,← mul_div_assoc,
            mul_one,div_self (by exact_mod_cast hz : (deg G (S.erase w) i:ℝ) ≠ 0)]
      · simp [hi]
    _ = 1 := by
      rw [← sum_filter,show filter (G.Adj w) (S.erase w) = nb G S w from
        (nb_erase G S w w).trans (erase_eq_of_notMem (center_out G S w)),
        sum_const,nsmul_eq_mul,mul_one_div]
      exact div_self (by exact_mod_cast ha.ne' : (deg G S w:ℝ) ≠ 0)

omit [Fintype V] in
theorem port_cap_vertex (S : Finset V) (H : C → C → Prop) (L : V → Finset C)
    (w i : V) (hw : w ∈ S) :
    leafCap G S H L w i * (∏ _j ∈ nb G (S.erase w) i, linkCap G S H L w i) =
    isoTerm G S L i * (if G.Adj w i then homEdge G S H L w i else 1) := by
  have hn : 0 ≤ homEdge G S H L w i := kFactor_nonneg _ _ _ _ _
  rw [prod_const,linkCap,← Real.rpow_mul_natCast hn]
  change leafCap G S H L w i * (homEdge G S H L w i) ^
    (port G (S.erase w) w i * (deg G (S.erase w) i:ℝ)) = _
  by_cases hi : G.Adj w i
  · have hne := (deg_pos G hw hi.symm).ne'
    by_cases hz : deg G (S.erase w) i = 0
    · simp [leafCap,isoTerm,hi,hne,hz]
    · have hd : (deg G (S.erase w) i:ℝ) ≠ 0 := by exact_mod_cast hz
      simp [leafCap,port,hi,hz,hd]
  · simp [leafCap,port,hi]

theorem port_cap_total {H : C → C → Prop} (hs : Std.Symm H)
    (S : Finset V) (L : V → Finset C) (w : V) (hw : w ∈ S) (ha : 0 < deg G S w) :
    (∏ i ∈ S.erase w, leafCap G S H L w i) *
      onEdges G (S.erase w) (fun i j => homEdge G S H L i j *
        (linkCap G S H L w i * linkCap G S H L w j)) = listUB G S H L := by
  have he : onEdges G (S.erase w) (fun i j => homEdge G S H L i j *
        (linkCap G S H L w i * linkCap G S H L w j)) =
      onEdges G (S.erase w) (homEdge G S H L) *
        onEdges G (S.erase w) (fun i j => linkCap G S H L w i * linkCap G S H L w j) := by
    simp only [onEdges,prod_mul_distrib]
  have h1 : isoTerm G S L w = 1 := ite_eq_right ha.ne'
  rw [he,split_prods G _ (fun i _ => linkCap G S H L w i),mul_comm (onEdges _ _ _),
    ← mul_assoc,← Finset.prod_mul_distrib,listUB,← mul_prod_erase _ _ hw,h1,one_mul,
    onEdges_erase G S w hw _ (homEdge_sym G hs S L),← mul_assoc,← Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i _ => port_cap_vertex G S H L w i hw) rfl

theorem listUB_step {H : C → C → Prop} (hs : Std.Symm H)
    (hc : triangleFree G ∨ H = properH) (S : Finset V)
    (L : V → Finset C) (w : V) (hw : maximumAt G S w) (ha : 0 < deg G S w) :
    ∑ x ∈ L w, listUB G (S.erase w) H (redLists G H L w x) ≤ listUB G S H L := by
  have hv := budget_prod (L w) (S.erase w)
    (fun i x => isoTerm G (S.erase w) (redLists G H L w x) i)
    (leafQ G S w) (leafCap G S H L w) (fun i _ => budget_leaf G hs S L w hw.1 ha i)
  have he := budget_edges G (L w) (S.erase w)
    (fun i j x => homEdge G (S.erase w) H (redLists G H L w x) i j)
    (fun i j => port G (S.erase w) w i / deg G S w + port G (S.erase w) w j / deg G S w)
    (fun i j => homEdge G S H L i j * (linkCap G S H L w i * linkCap G S H L w j))
    (budget_internal G hs hc S L w hw)
  have hb := budget_mul hv he
  rw [port_total G S w ha,port_cap_total G hs S L w hw.1 ha] at hb
  simpa only [listUB,div_one,Real.rpow_one] using hb.pos one_pos

noncomputable def listMaps (S : Finset V) (H : C → C → Prop) (L : V → Finset C) :=
  (Fintype.piFinset (fun i : ↥S => L i.val)).filter
    (fun f => ∀ i j : ↥S, G.Adj i.val j.val → H (f i) (f j))

noncomputable def listCount (S : Finset V) (H : C → C → Prop) (L : V → Finset C) :=
  (listMaps G S H L).card

omit [Fintype V] in
theorem listMaps_mem (S : Finset V) (H : C → C → Prop) (L : V → Finset C) (f : ↥S → C) :
    f ∈ listMaps G S H L ↔
      (∀ i : ↥S, f i ∈ L i.val) ∧ ∀ i j : ↥S, G.Adj i.val j.val → H (f i) (f j) := by
  simp only [listMaps,Finset.mem_filter,Fintype.mem_piFinset]

omit [Fintype V] [DecidableEq V] in
theorem redLists_mem (H : C → C → Prop) (L : V → Finset C) (w i : V) (x y : C) :
    y ∈ redLists G H L w x i ↔ y ∈ L i ∧ (G.Adj w i → H x y) := by
  by_cases h : G.Adj w i <;> simp [redLists,h,keep]

omit [Fintype V] in
theorem listCount_recur {H : C → C → Prop} (hs : Std.Symm H) (S : Finset V)
    (L : V → Finset C) (w : V) (hw : w ∈ S) :
    listCount G S H L =
      ∑ x ∈ L w, listCount G (S.erase w) H (redLists G H L w x) := by
  let W : ↥S := ⟨w,hw⟩
  let T := S.erase w
  let ι : ↥T → ↥S := fun i => ⟨i.val,mem_of_mem_erase i.property⟩
  let go' : (↥S → C) → Σ _x : C, ↥T → C := fun f => ⟨f W,fun i => f (ι i)⟩
  let back : (Σ _x : C, ↥T → C) → ↥S → C := fun p i =>
    if h : i.val = w then p.1 else p.2 ⟨i.val,mem_erase.mpr ⟨h,i.property⟩⟩
  have bw (p) : back p W = p.1 := dite_eq_left rfl
  have bi (p) (i : ↥T) : back p (ι i) = p.2 i :=
    dite_eq_right (mem_erase.mp i.property).1
  have casesS (i : ↥S) : i = W ∨ ∃ j, i = ι j := by
    by_cases h : i.val = w
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr ⟨⟨i.val,mem_erase.mpr ⟨h,i.property⟩⟩,rfl⟩
  unfold listCount
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun f _ => go' f) (fun p _ => back p) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hl,he⟩ := (listMaps_mem G _ _ _ _).mp hf
    refine mem_sigma.mpr ⟨hl W,(listMaps_mem G _ _ _ _).mpr ⟨?_,fun i j => he (ι i) (ι j)⟩⟩
    exact fun i => (redLists_mem G _ _ _ _ _ _).mpr ⟨hl (ι i),he W (ι i)⟩
  · intro p hp
    obtain ⟨hw',hm⟩ := mem_sigma.mp hp
    obtain ⟨hl,he⟩ := (listMaps_mem G _ _ _ _).mp hm
    have hx (i : ↥T) := (redLists_mem G _ _ _ _ _ _).mp (hl i)
    refine (listMaps_mem G _ _ _ _).mpr ⟨?_,?_⟩
    · intro i
      rcases casesS i with rfl | ⟨j,rfl⟩
      · rw [bw]
        exact hw'
      · rw [bi]
        exact (hx j).1
    · intro i j hij
      rcases casesS i with rfl | ⟨k,rfl⟩ <;> rcases casesS j with rfl | ⟨l,rfl⟩
      · exact (hij.ne rfl).elim
      · rw [bw,bi]
        exact (hx l).2 hij
      · rw [bi,bw]
        exact hs.symm _ _ ((hx k).2 hij.symm)
      · rw [bi,bi]
        exact he k l hij
  · intro f _
    funext i
    rcases casesS i with rfl | ⟨j,rfl⟩
    · exact bw (go' f)
    · exact bi (go' f) j
  · rintro ⟨x,f⟩ _
    exact congrArg₂ (fun (x : C) (f : ↥T → C) => Sigma.mk (β:=fun _ : C => ↥T → C) x f)
      (bw ⟨x,f⟩) (funext fun i => bi ⟨x,f⟩ i)

theorem listCount_stable (H : C → C → Prop) (S : Finset V) (L : V → Finset C)
    (hz : ∀ i ∈ S, deg G S i = 0) :
    (listCount G S H L:ℝ) = listUB G S H L := by
  have h0 (i) (hi : i ∈ S) : nb G S i = ∅ := card_eq_zero.mp (hz i hi)
  have he : onEdges G S (homEdge G S H L) = 1 := by
    refine prod_eq_one fun i hi => ?_
    simp [h0 i hi]
  have hl : listMaps G S H L = Fintype.piFinset (fun i : ↥S => L i.val) := by
    refine Finset.filter_true_of_mem fun _ _ i j hij => ?_
    exact ((deg_pos G j.property hij).ne' (hz _ i.property)).elim
  rw [listUB,he,mul_one,listCount,hl,Fintype.card_piFinset,Nat.cast_prod]
  refine (prod_finset_coe (fun i => ((L i).card:ℝ)) S).trans ?_
  exact prod_congr rfl fun i hi => (ite_eq_left (hz i hi)).symm

theorem listCount_bound {H : C → C → Prop} (hs : Std.Symm H)
    (hc : triangleFree G ∨ H = properH) (S : Finset V) (L : V → Finset C) :
    (listCount G S H L:ℝ) ≤ listUB G S H L := by
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    by_cases hz : ∀ i ∈ S, deg G S i = 0
    · exact (listCount_stable G H S L hz).le
    push Not at hz
    obtain ⟨i,hi,hpos⟩ := hz
    obtain ⟨w,hw,hm⟩ := exists_max_image S (deg G S) ⟨i,hi⟩
    have ha := (Nat.pos_of_ne_zero hpos).trans_le (hm i hi)
    rw [listCount_recur G hs S L w hw,Nat.cast_sum]
    refine (sum_le_sum fun x _ => ih (S.erase w) (erase_ssubset hw) (redLists G H L w x)).trans ?_
    exact listUB_step G hs hc S L w ⟨hw,hm⟩ ha

def homRule (H : C → C → Prop) (f : V → C) := ∀ i j, G.Adj i j → H (f i) (f j)

noncomputable def homN [Fintype C] (H : C → C → Prop) :=
  (univ.filter (homRule G H)).card

noncomputable def colorN (q : ℕ) :=
  (univ.filter (fun f : V → Fin q => ∀ i j, G.Adj i j → f i ≠ f j)).card

theorem listCount_univ [Fintype C] (H : C → C → Prop) :
    listCount G univ H (fun _ => univ) = homN G H := by
  unfold listCount homN
  refine Finset.card_bij' (fun f _ i => f ⟨i,mem_univ _⟩)
    (fun f _ i => f i.val) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro f hf
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact fun i j => ((listMaps_mem G _ _ _ f).mp hf).2 ⟨i,mem_univ _⟩ ⟨j,mem_univ _⟩
  · intro f hf
    exact (listMaps_mem G _ _ _ _).mpr ⟨fun _ => mem_univ _,fun i j => (mem_filter.mp hf).2 i.val j.val⟩

theorem homN_K [Fintype C] {H : C → C → Prop} (hs : Std.Symm H) (a b : ℕ) :
    (homN (completeK a b) H:ℝ) = listK H univ univ a b := by
  rw [homN,← Finset.sum_boole,listK_expand]
  simp only [wordsOn,Fintype.piFinset_univ,bitH]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun f => ?_
  have he : homRule (completeK a b) H f ↔
      ∀ i j, H (f (.inr i)) (f (.inl j)) := by
    constructor
    · exact fun h i j => h (.inr i) (.inl j) trivial
    · rintro h (i|i) (j|j) hij
      · exact False.elim hij
      · exact hs.symm _ _ (h j i)
      · exact h i j
      · exact False.elim hij
  rw [he]
  simp only [Finset.prod_boole,Finset.mem_univ,forall_const]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

noncomputable def homWeight [Fintype C] (H : C → C → Prop) (i j : V) :=
  (homN (completeK (deg G univ i) (deg G univ j)) H : ℝ) ^
    (1/((deg G univ i:ℝ) * deg G univ j))

theorem homN_bound [Fintype C] {H : C → C → Prop}
    (hs : Std.Symm H) (hc : triangleFree G ∨ H = properH) (hn : noIso G univ) :
    (homN G H:ℝ) ≤ onEdges G univ (homWeight G H) := by
  have h := listCount_bound G hs hc univ (fun _ => univ)
  have h0 : ∏ i : V, isoTerm G univ (fun _ => (univ:Finset C)) i = 1 :=
    prod_eq_one fun i hi => ite_eq_right (hn i hi).ne'
  have he : homEdge G univ H (fun _ => univ) = homWeight G H := by
    funext i j
    rw [homEdge,kFactor,homWeight,homN_K hs,listK_swap hs]
  rw [listCount_univ,listUB,h0,one_mul,he] at h
  exact h

theorem homN_regular [Fintype C] {H : C → C → Prop}
    (hs : Std.Symm H) (hc : triangleFree G ∨ H = properH) (d : ℕ) (hd : 0 < d)
    (hr : regularOn G univ d) :
    (homN G H:ℝ) ≤ (homN (completeK d d) H:ℝ) ^ ((Fintype.card V:ℝ)/(2*d)) := by
  have hn : noIso G univ := fun i hi => (hr i hi).symm ▸ hd
  let b : ℝ := homN (completeK d d) H
  have hb : 0 ≤ b := Nat.cast_nonneg _
  let z := b^(1/((d:ℝ)*d))
  have hz : 0 ≤ z := Real.rpow_nonneg hb _
  have hw : homWeight G H = fun _ _ => z := by
    funext i j
    let m (a b : ℕ) := (homN (completeK a b) H:ℝ) ^ (1/((a:ℝ)*b))
    change m (deg G univ i) (deg G univ j) = m d d
    rw [hr i (mem_univ _),hr j (mem_univ _)]
  refine (homN_bound G hs hc hn).trans_eq ?_
  rw [hw]
  apply (pow_left_inj₀ (a:=onEdges G univ fun _ _ => z) (prod_nonneg fun _ _ => prod_nonneg fun _ _ => hz)
    (Real.rpow_nonneg hb _) (by decide : (2:ℕ) ≠ 0)).mp
  rw [onEdges_sq G _ _ (fun _ _ => rfl)]
  have he (i : V) : (∏ _j ∈ nb G univ i, z) = z^d := by
    rw [prod_const,show (nb G univ i).card = d from hr i (mem_univ _)]
  simp only [he,prod_const,card_univ,z,← Real.rpow_mul_natCast hb]
  congr 1
  push_cast
  field_simp

omit [Fintype V] in
theorem bi_triangleFree (L R : Finset V) (hb : bigraph G L R) (hu : ∀ i, i ∈ L ∪ R) :
    triangleFree G := by
  intro w i j hwi hwj hij
  rcases mem_union.mp (hu w) with h | h
  · exact hb.2.2 i ((mem_union.mp (hu i)).resolve_left fun a => hb.2.1 w h i a hwi)
      j ((mem_union.mp (hu j)).resolve_left fun a => hb.2.1 w h j a hwj) hij
  · exact hb.2.1 i ((mem_union.mp (hu i)).resolve_right fun a => hb.2.2 w h i a hwi)
      j ((mem_union.mp (hu j)).resolve_right fun a => hb.2.2 w h j a hwj) hij

theorem color_hom (q : ℕ) : homN G (properH (C:=Fin q)) = colorN G q := by
  unfold homN colorN
  exact congrArg Finset.card (filter_congr fun _ _ => Iff.rfl)

def claim_72 : Prop :=
  ∀ (q : ℕ), 3 ≤ q → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (d : ℕ), 0 < d → regularOn G univ d →
    (colorN G q:ℝ) ≤ (colorN (completeK d d) q:ℝ)^((Fintype.card V:ℝ)/(2*d))

theorem prove_claim_72 : claim_72 := by
  intro q _ V _ _ G d hd hr
  rw [← color_hom,← color_hom]
  exact homN_regular G proper_sym (Or.inr rfl) d hd hr

def claim_73 : Prop :=
  ∀ (q : ℕ), 3 ≤ q → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (d : ℕ), 0 < d → regularOn G univ d → ∀ L R, bigraph G L R → L ∪ R = univ →
    (colorN G q:ℝ) ≤ (colorN (completeK d d) q:ℝ)^((Fintype.card V:ℝ)/(2*d))

theorem prove_claim_73 : claim_73 :=
  fun q hq V _ _ G d hd hr _ _ _ _ => prove_claim_72 q hq V G d hd hr

def claim_74 : Prop :=
  ∀ (q : ℕ), 3 ≤ q → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (d : ℕ), (d = 3 ∨ d = 4) → regularOn G univ d →
    (colorN G q:ℝ) ≤ (colorN (completeK d d) q:ℝ)^((Fintype.card V:ℝ)/(2*d))

theorem prove_claim_74 : claim_74 :=
  fun q hq V _ _ G d hd hr => prove_claim_72 q hq V G d (by omega) hr

def claim_75 : Prop :=
  ∀ (q : ℕ), 3 ≤ q → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    noIso G univ → (colorN G q:ℝ) ≤ onEdges G univ (fun i j =>
      (colorN (completeK (deg G univ i) (deg G univ j)) q:ℝ) ^
        (1/((deg G univ i:ℝ) * deg G univ j)))

theorem prove_claim_75 : claim_75 := by
  intro q _ V _ _ G hn
  have h := homN_bound G (H:=properH (C:=Fin q)) proper_sym (Or.inr rfl) hn
  unfold homWeight at h
  simpa only [color_hom] using h

noncomputable def colorsOn (S : Finset V) (q : ℕ) :=
  listCount G S (properH (C:=Fin q)) (fun _ => univ)

theorem colors_edgeless (S : Finset V) (q : ℕ) (hz : ∀ i ∈ S, deg G S i = 0) :
    colorsOn G S q = q^S.card := by
  have he : onEdges G S (homEdge G S (properH (C:=Fin q)) (fun _ => univ)) = 1 := by
    refine prod_eq_one fun i hi => ?_
    rw [show nb G S i = ∅ from card_eq_zero.mp (hz i hi)]
    simp
  have hi (i) (h : i ∈ S) : isoTerm G S (fun _ => (univ:Finset (Fin q))) i = q := by
    simp [isoTerm,hz i h]
  have hm := listCount_stable G (properH (C:=Fin q)) S (fun _ => univ) hz
  rw [listUB,he,mul_one,prod_congr rfl hi,prod_const] at hm
  unfold colorsOn
  exact_mod_cast hm

def claim_76 : Prop :=
  ∀ (q : ℕ), 3 ≤ q → ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (w : V), w ∈ S →
    colorsOn G S q = colorsOn G (S.erase w) q + colorsOn G (restV G S w) q

theorem prove_claim_76 : claim_76 := by
  intro q hq h
  have hm := h (Fin 1) ⊥ univ 0 (mem_univ _)
  have hz (S : Finset (Fin 1)) : ∀ i ∈ S, deg ⊥ S i = 0 := by simp [deg,nb]
  rw [colors_edgeless _ _ _ (hz _),colors_edgeless _ _ _ (hz _),
    colors_edgeless _ _ _ (hz _)] at hm
  have h0 : (univ : Finset (Fin 1)).erase 0 = ∅ := by ext i; fin_cases i; simp
  have h1 : restV (⊥ : SimpleGraph (Fin 1)) univ 0 = ∅ :=
    subset_empty.mp (h0 ▸ rest_sub _ _ _)
  rw [h0,h1] at hm
  simp only [card_univ,Fintype.card_fin,pow_one,Finset.card_empty,pow_zero] at hm
  omega

def claim_77 : Prop :=
  ∀ (V C : Type) [DecidableEq V] [DecidableEq C] (G : SimpleGraph V)
    (S : Finset V) (L : V → Finset C) (w : V), w ∈ S →
    listCount G S properH L = ∑ x ∈ L w, listCount G (S.erase w) properH
      (fun i => if G.Adj w i then (L i).erase x else L i)

theorem prove_claim_77 : claim_77 := by
  intro V C _ _ G S L w hw
  rw [listCount_recur G proper_sym S L w hw]
  refine sum_congr rfl fun x _ => congrArg (listCount G (S.erase w) properH) ?_
  funext i
  rw [redLists,keep_erase]

def claim_78 : Prop :=
  ∀ (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] (G : SimpleGraph V)
    (H : C → C → Prop), Std.Symm H → ∀ d : ℕ, 0 < d → regularOn G univ d →
    ∀ L R, bigraph G L R → L ∪ R = univ →
    (homN G H:ℝ) ≤ (homN (completeK d d) H:ℝ)^((Fintype.card V:ℝ)/(2*d))

theorem prove_claim_78 : claim_78 := by
  intro V C _ _ _ G H hs d hd hr L R hb hu
  exact homN_regular G hs (Or.inl (bi_triangleFree G L R hb fun i => hu.symm ▸ mem_univ i)) d hd hr

def indepTarget (x y : Bool) := x = true → y = true → False

def claim_79 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    homN G indepTarget = indep G univ

theorem prove_claim_79 : claim_79 := by
  intro V _ _ G
  rw [homN,indep,Finset.powerset_univ,Finset.card_filter,Finset.card_filter]
  apply Fintype.sum_equiv (boolSets V)
  intro f
  exact ite_congr (propext (bool_stable G f)) (fun _ => rfl) (fun _ => rfl)

def claim_80 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (q : ℕ),
    homN G (properH (C:=Fin q)) = colorN G q

theorem prove_claim_80 : claim_80 := fun _ _ _ G q => color_hom G q

theorem constant_count (v : V)
    (h : ∀ f : V → Bool, homRule G Eq f → ∀ i, f i = f v) :
    homN G (Eq : Bool → Bool → Prop) = 2 := by
  let e : {f : V → Bool // homRule G Eq f} ≃ Bool :=
    { toFun := fun f => f.val v
      invFun := fun b => ⟨fun _ => b,fun _ _ _ => rfl⟩
      left_inv := fun f => Subtype.ext (funext fun i => (h _ f.property i).symm)
      right_inv := fun _ => rfl }
  rw [homN,← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_bool]

def smallTri := (⊤ : SimpleGraph (Fin 3))

theorem tri_regular : regularOn smallTri univ 2 := by
  intro i _
  have he : nb smallTri univ i = univ.erase i := by
    ext j
    rw [nb_mem,mem_erase]
    simp [smallTri,ne_comm]
  rw [deg,he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem tri_loop_count : homN smallTri (Eq : Bool → Bool → Prop) = 2 := by
  apply constant_count smallTri 0
  intro f h i
  by_cases hi : i = 0
  · rw [hi]
  exact h _ _ (by simpa [smallTri] using hi)

theorem bic_loop_count : homN (completeK 2 2) (Eq : Bool → Bool → Prop) = 2 := by
  apply constant_count _ (.inl 0)
  intro f h i
  cases i with
  | inl i => exact (h (.inl i) (.inr 0) trivial).trans (h (.inr 0) (.inl 0) trivial)
  | inr j => exact h (.inr j) (.inl 0) trivial

def claim_81 : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (d : ℕ),
    0 < d ∧ regularOn G univ d ∧
    (¬ ∃ L R, bigraph G L R ∧ L ∪ R = univ) ∧
    (homN (completeK d d) (Eq : Bool → Bool → Prop):ℝ)^((Fintype.card V:ℝ)/(2*d)) <
      (homN G (Eq : Bool → Bool → Prop):ℝ)

theorem prove_claim_81 : claim_81 := by
  refine ⟨Fin 3,inferInstance,inferInstance,smallTri,2,by decide,tri_regular,?_,?_⟩
  · rintro ⟨L,R,hb,hu⟩
    have ht := bi_triangleFree smallTri L R hb fun i => hu.symm ▸ mem_univ i
    exact ht 0 1 2 (by simp [smallTri]) (by simp [smallTri]) (by simp [smallTri])
  · rw [tri_loop_count,bic_loop_count,Fintype.card_fin]
    push_cast
    exact (Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num)
      (show (3:ℝ)/(2*2) < 1 by norm_num)).trans_eq (Real.rpow_one 2)

def claim_82 : Prop :=
  ∀ (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] (G : SimpleGraph V)
    (H : C → C → Prop), Std.Symm H → ∀ d : ℕ, 0 < d → regularOn G univ d →
    triangleFree G →
    (homN G H:ℝ) ≤ (homN (completeK d d) H:ℝ)^((Fintype.card V:ℝ)/(2*d))

theorem prove_claim_82 : claim_82 :=
  fun _ _ _ _ _ G _ hs d hd hr ht => homN_regular G hs (Or.inl ht) d hd hr

def claim_83 : Prop :=
  ∀ (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] (G : SimpleGraph V)
    (H : C → C → Prop), Std.Symm H → triangleFree G → noIso G univ →
    (homN G H:ℝ) ≤ onEdges G univ (fun i j =>
      (homN (completeK (deg G univ i) (deg G univ j)) H:ℝ) ^
        (1/((deg G univ i:ℝ) * deg G univ j)))

theorem prove_claim_83 : claim_83 :=
  fun _ _ _ _ _ G _ hs ht hn => homN_bound G hs (Or.inl ht) hn

def switchColor (f g : V → C) (σ : V → Bool) : V ⊕ V → C
  | .inl i => if σ i then g i else f i
  | .inr i => if σ i then f i else g i

def claim_84 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (f g : V → Fin q),
    homRule G properH f ∧ homRule G properH g ∧
    ∀ σ : V → Bool, ¬ homRule (cover G) properH (switchColor f g σ)

theorem prove_claim_84 : claim_84 := by
  intro q hq
  let f : Fin 3 → Fin q := Fin.castLE hq
  let g : Fin 3 → Fin q := fun i => f (i+1)
  have hinj : Function.Injective f := Fin.castLE_injective hq
  have hg : Function.Injective g := fun _ _ he => add_right_cancel (hinj he)
  refine ⟨Fin 3,inferInstance,smallTri,f,g,?_,?_,?_⟩
  · exact fun _ _ h => hinj.ne h.ne
  · exact fun _ _ h => hg.ne h.ne
  intro σ he
  have hp (i j : Fin 3) (h : i ≠ j) (heq : g i = f j) : σ i ≠ σ j := by
    intro hij
    have had : smallTri.Adj i j := by simpa [smallTri] using h
    cases hj : σ j
    · exact he (.inr i) (.inl j) had.symm (by simp [switchColor,hij,hj,heq])
    · exact he (.inl i) (.inr j) had (by simp [switchColor,hij,hj,heq])
  have h0 := hp 0 1 (by decide) rfl
  have h1 := hp 1 2 (by decide) rfl
  have h2 := hp 2 0 (by decide) rfl
  cases ha : σ 0 <;> cases hb : σ 1 <;> cases hc : σ 2 <;> simp_all only [ne_eq,not_true_eq_false]

theorem homN_with_isolates [Fintype C] {H : C → C → Prop}
    (hs : Std.Symm H) (hc : triangleFree G ∨ H = properH) :
    (homN G H:ℝ) ≤ (Fintype.card C:ℝ)^(isoNum G univ) * onEdges G univ (homWeight G H) := by
  have h := listCount_bound G hs hc univ (fun _ => univ)
  have he : homEdge G univ H (fun _ => univ) = homWeight G H := by
    funext i j
    rw [homEdge,kFactor,homWeight,homN_K hs,listK_swap hs]
  rw [listCount_univ,listUB,he] at h
  refine h.trans_eq (congrArg₂ (· * ·) ?_ rfl)
  simp only [isoTerm,card_univ,isoNum,← Finset.prod_filter,prod_const]

theorem singleton_warning (q : ℕ) (hq : 3 ≤ q) :
    let G₁ : SimpleGraph (Fin 1) := ⊥
    triangleFree G₁ ∧ colorN G₁ q = q ∧
      (homN G₁ (properH (C:=Fin q)):ℝ) > onEdges G₁ univ (homWeight G₁ (properH (C:=Fin q))) := by
  intro G₁
  have hn (i) : nb G₁ univ i = ∅ := by simp [G₁,nb]
  have h0 : ∀ i ∈ univ, deg G₁ univ i = 0 := fun i _ => card_eq_zero.mpr (hn i)
  have hc := colors_edgeless G₁ univ q h0
  rw [colorsOn,listCount_univ,color_hom,card_univ,Fintype.card_fin,pow_one] at hc
  refine ⟨fun _ _ _ h => h.elim,hc,?_⟩
  rw [color_hom,hc]
  simp only [onEdges,hn,Finset.filter_empty,Finset.prod_empty,Finset.prod_const_one]
  exact_mod_cast (show 1 < q by omega)

def claim_85 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    indPoly G univ 1 = (indep G univ:ℝ) ∧ ∀ p : ℝ, 0 < p →
    let I := (univ:Finset V).powerset.filter (stableIn G)
    indPoly G univ p = ∑ T ∈ I, p^T.card ∧ 0 < indPoly G univ p ∧
    (∀ T ∈ I, 0 < p^T.card / indPoly G univ p) ∧
    (∑ T ∈ I, p^T.card / indPoly G univ p) = 1

theorem prove_claim_85 : claim_85 := by
  intro V _ G
  refine ⟨part_one G univ,?_⟩
  intro p hp I
  have h := poly_positive G hp.le
  refine ⟨poly_expansion G univ p,h,fun _ _ => by positivity,?_⟩
  rw [← Finset.sum_div,← poly_expansion G univ p,div_self h.ne']

def claim_86 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), noIso G univ →
    (∀ i, deg G univ i ≤ 5) →
    (indep G univ:ℝ) ≤ onEdges G univ (fun i j =>
      (indep (completeK (deg G univ i) (deg G univ j)) univ:ℝ) ^
        (1/((deg G univ i:ℝ) * deg G univ j)))

theorem prove_claim_86 : claim_86 :=
  fun _ _ _ G hn _ => (prove_claim_40 _ G hn).1

def claim_87 : Prop :=
  ∀ p q u v w : ℝ, 0 ≤ p → 0 ≤ q → 1 ≤ u → u ≤ w → 1 ≤ v → v ≤ w →
    let common := fun x => mainLeft p q u v w = x ∧ mainRight p q u v w = x
    (v = 1 → common ((1+q)^w+p)) ∧ (p = 0 → common ((1+q)^w)) ∧
    (q = 0 → common ((1+p)^(w*(v-1)/u+1)))

theorem prove_claim_87 : claim_87 := by
  intro p q u v w hp hq hu hw hv hv' common
  have he : ∀ x, (v = 1 ∨ w = u ∨ p*q = 0) → mainLeft p q u v w = x → common x :=
    fun _ h e => ⟨e,((prove_claim_27 p q u v w hp hq hu hw hv hv').2.mpr h).symm.trans e⟩
  refine ⟨fun h => he _ (.inl h) ?_,fun h => he _ (.inr (.inr (mul_eq_zero.mpr (.inl h)))) ?_,
    fun h => he _ (.inr (.inr (mul_eq_zero.mpr (.inr h)))) ?_⟩
  · rw [h]
    simp only [mainLeft,mix,sub_self,zero_mul,Real.rpow_zero,one_mul,add_sub_cancel_right,
      ← Real.rpow_mul (by positivity : 0 ≤ 1+q),mul_div_cancel₀ _ (by positivity : u ≠ 0)]
    ring
  · rw [h]
    simp only [mainLeft,mix,mul_zero,zero_add,add_zero,Real.one_rpow,add_sub_cancel_right,
      ← Real.rpow_mul (by positivity : 0 ≤ 1+q),mul_div_cancel₀ _ (by positivity : u ≠ 0)]
  · rw [h]
    have hp' : 0 < 1+p := by positivity
    simp only [mainLeft,mix,add_zero,Real.one_rpow,add_sub_cancel_left,← Real.rpow_mul hp'.le]
    rw [show w*(v-1)/u=(v-1)*(w/u) by ring,Real.rpow_add hp',Real.rpow_one]
    ring

end Audit.A3701
