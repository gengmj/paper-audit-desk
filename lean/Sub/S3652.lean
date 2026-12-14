import Audit.A3505

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3652

open Audit.A3505

theorem monomial_of_hamW_one {F : Type} [Field F] {n : ℕ} (hn : 0 < n) {lam : F}
    {y : QAlg F n lam} (hy : hamW n lam y = 1) :
    ∃ (c : F) (j : ℕ), c ≠ 0 ∧ j < n ∧ y = algebraMap F (QAlg F n lam) c
      * (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) Polynomial.X) ^ j := by
  classical
  have hcard : (repOf n lam y).support.card = 1 := hy
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  have hdeg : (repOf n lam y).natDegree < n := repOf_natDegree_lt hn lam y
  have hjmem : j ∈ (repOf n lam y).support := by rw [hj]; simp
  have hcoeff : (repOf n lam y).coeff j ≠ 0 := by
    intro h0
    rw [Polynomial.mem_support_iff] at hjmem
    exact hjmem h0
  have hjlt : j < n := by
    by_contra h
    push Not at h
    exact hcoeff (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg h))
  set c := (repOf n lam y).coeff j with hc_def
  have hc : c ≠ 0 := hcoeff
  have hp : repOf n lam y = Polynomial.C c * Polynomial.X ^ j := by
    conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq (repOf n lam y)]
    rw [Polynomial.sum, hj, Finset.sum_singleton]
  refine ⟨c, j, hc, hjlt, ?_⟩
  calc y = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) (repOf n lam y) :=
        (repOf_spec n lam y).symm
    _ = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam})
          (Polynomial.C c * Polynomial.X ^ j) := by rw [hp]
    _ = algebraMap F (QAlg F n lam) c
          * (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C lam}) Polynomial.X) ^ j := by
        rw [map_mul, map_pow, algebraMap_quot_C]

theorem solution_claim_4 : claim_4 := by
  intro F _ _ ξ hξ hgen n hn lam mu hlam hmu hiso
  classical
  obtain ⟨φ, hφ⟩ := hiso
  by_cases hn1 : n = 1
  · have htop : ∀ (z : F) (hz : z ≠ 0),
        Subgroup.closure {Units.mk0 z hz, (Units.mk0 ξ hξ) ^ n} = ⊤ := by
      intro z hz
      rw [hn1, pow_one]
      apply top_le_iff.mp
      rw [← Subgroup.zpowers_mk0_eq_top hξ hgen]
      exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    rw [htop lam hlam, htop mu hmu]
  · have hn2 : 1 < n := by omega
    set xmu : QAlg F n mu := Ideal.Quotient.mk _ Polynomial.X with hxmu
    set xlam : QAlg F n lam := Ideal.Quotient.mk _ Polynomial.X with hxlam
    have hrepX : ∀ (z : F), repOf n z (Ideal.Quotient.mk _ Polynomial.X) = Polynomial.X := by
      intro z
      rw [repOf_mk hn z]
      exact modPoly_eq_self_of_natDegree_lt hn (by rw [Polynomial.natDegree_X]; omega)
    have hxw : ∀ (z : F), hamW n z (Ideal.Quotient.mk _ Polynomial.X) = 1 := by
      intro z
      rw [hamW, hrepX z]
      simp
    have hw_phi : hamW n lam (φ xmu) = 1 := by
      have h := hφ xmu 0
      simpa [hxw mu, map_zero, hxmu] using h
    obtain ⟨c, j, hc, hjlt, hφx⟩ := monomial_of_hamW_one hn hw_phi
    have hxmun : xmu ^ n = algebraMap F (QAlg F n mu) mu := by
      rw [hxmu]; exact mk_X_pow_eq n mu
    have hxlamn : xlam ^ n = algebraMap F (QAlg F n lam) lam := by
      rw [hxlam]; exact mk_X_pow_eq n lam
    have hkey : algebraMap F (QAlg F n lam) mu
        = algebraMap F (QAlg F n lam) (c ^ n * lam ^ j) := by
      calc algebraMap F (QAlg F n lam) mu
          = φ (algebraMap F (QAlg F n mu) mu) := (AlgEquiv.commutes φ mu).symm
        _ = φ (xmu ^ n) := by rw [hxmun]
        _ = (φ xmu) ^ n := map_pow φ xmu n
        _ = (algebraMap F (QAlg F n lam) c * xlam ^ j) ^ n := by rw [hφx]
        _ = algebraMap F (QAlg F n lam) (c ^ n * lam ^ j) := by
            rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j n, pow_mul, hxlamn, ← map_pow, ← map_mul]
    have hC : Polynomial.C mu = Polynomial.C (c ^ n * lam ^ j) := by
      apply eq_of_mk_eq_of_natDegree_lt (n := n) (lam := lam)
      · rwa [← algebraMap_quot_C, ← algebraMap_quot_C]
      · rw [Polynomial.natDegree_C]; exact hn
      · rw [Polynomial.natDegree_C]; exact hn
    have hmu_eq : mu = c ^ n * lam ^ j := Polynomial.C_injective hC
    have hw_phi' : hamW n mu (φ.symm xlam) = 1 := by
      have h := hφ (φ.symm xlam) 0
      simp only [AlgEquiv.apply_symm_apply, map_zero, sub_zero] at h
      have h1 : hamW n lam xlam = 1 := by rw [hxlam]; exact hxw lam
      rw [h1] at h
      exact h.symm
    obtain ⟨c', j', hc', hj'lt, hφ'x⟩ := monomial_of_hamW_one hn hw_phi'
    have hkey' : algebraMap F (QAlg F n mu) lam
        = algebraMap F (QAlg F n mu) (c' ^ n * mu ^ j') := by
      calc algebraMap F (QAlg F n mu) lam
          = φ.symm (algebraMap F (QAlg F n lam) lam) := (AlgEquiv.commutes φ.symm lam).symm
        _ = φ.symm (xlam ^ n) := by rw [hxlamn]
        _ = (φ.symm xlam) ^ n := map_pow φ.symm xlam n
        _ = (algebraMap F (QAlg F n mu) c' * xmu ^ j') ^ n := by rw [hφ'x]
        _ = algebraMap F (QAlg F n mu) (c' ^ n * mu ^ j') := by
            rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j' n, pow_mul, hxmun, ← map_pow, ← map_mul]
    have hC' : Polynomial.C lam = Polynomial.C (c' ^ n * mu ^ j') := by
      apply eq_of_mk_eq_of_natDegree_lt (n := n) (lam := mu)
      · rwa [← algebraMap_quot_C, ← algebraMap_quot_C]
      · rw [Polynomial.natDegree_C]; exact hn
      · rw [Polynomial.natDegree_C]; exact hn
    have hlam_eq : lam = c' ^ n * mu ^ j' := Polynomial.C_injective hC'
    obtain ⟨t, ht⟩ := hgen c hc
    obtain ⟨t', ht'⟩ := hgen c' hc'
    have hcu : Units.mk0 c hc = (Units.mk0 ξ hξ) ^ t := by
      apply Units.ext
      simp [Units.val_pow_eq_pow_val, ht]
    have hcu' : Units.mk0 c' hc' = (Units.mk0 ξ hξ) ^ t' := by
      apply Units.ext
      simp [Units.val_pow_eq_pow_val, ht']
    have hmu_mem : Units.mk0 mu hmu ∈ Subgroup.closure {Units.mk0 lam hlam, (Units.mk0 ξ hξ) ^ n} := by
      have hmu_u : Units.mk0 mu hmu = (Units.mk0 c hc) ^ n * (Units.mk0 lam hlam) ^ j := by
        apply Units.ext
        simp [Units.val_pow_eq_pow_val, Units.val_mk0, hmu_eq]
      have hpow : ((Units.mk0 ξ hξ) ^ t) ^ n = ((Units.mk0 ξ hξ) ^ n) ^ t := pow_right_comm _ t n
      rw [hmu_u, hcu, hpow]
      exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
        (pow_mem (Subgroup.subset_closure (by simp)) _)
    have hlam_mem : Units.mk0 lam hlam ∈ Subgroup.closure {Units.mk0 mu hmu, (Units.mk0 ξ hξ) ^ n} := by
      have hlam_u : Units.mk0 lam hlam = (Units.mk0 c' hc') ^ n * (Units.mk0 mu hmu) ^ j' := by
        apply Units.ext
        simp [Units.val_pow_eq_pow_val, Units.val_mk0, hlam_eq]
      have hpow' : ((Units.mk0 ξ hξ) ^ t') ^ n = ((Units.mk0 ξ hξ) ^ n) ^ t' := pow_right_comm _ t' n
      rw [hlam_u, hcu', hpow']
      exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
        (pow_mem (Subgroup.subset_closure (by simp)) _)
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hlam_mem
      · exact Subgroup.subset_closure (by simp)
    · rw [Subgroup.closure_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hmu_mem
      · exact Subgroup.subset_closure (by simp)

theorem solution : Audit.A3505.claim_7 := by
  intro F _ _ ξ hξ hgen n hn lam hlam hiso
  classical
  have hcl := solution_claim_4 F ξ hξ hgen n hn lam 1 hlam one_ne_zero hiso
  have hzp : Subgroup.closure {Units.mk0 (1 : F) one_ne_zero, (Units.mk0 ξ hξ) ^ n}
      = Subgroup.zpowers ((Units.mk0 ξ hξ) ^ n) := by
    rw [Subgroup.zpowers_eq_closure]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · have h1 : Units.mk0 (1 : F) one_ne_zero = 1 := by
          apply Units.ext
          simp
        rw [h1]
        exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (Set.mem_singleton _)
    · apply Subgroup.closure_mono
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hmem : Units.mk0 lam hlam ∈ Subgroup.zpowers ((Units.mk0 ξ hξ) ^ n) := by
    rw [← hzp, ← hcl]
    exact Subgroup.subset_closure (by simp)
  obtain ⟨i, hi⟩ := exists_nat_pow_eq_of_mem_zpowers hmem
  refine ⟨(ξ ^ i)⁻¹, inv_ne_zero (pow_ne_zero _ hξ), ?_⟩
  have hval : (ξ ^ i) ^ n = lam := by
    have h := congrArg (fun z : Fˣ => (z : F)) hi
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at h
    rw [← pow_mul, mul_comm n i, pow_mul] at h
    exact h
  rw [inv_pow, hval, inv_mul_cancel₀ hlam]

end Sub.S3652
