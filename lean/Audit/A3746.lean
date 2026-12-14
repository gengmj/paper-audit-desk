import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3746

open Polynomial

abbrev CycR (p a n : ℕ) : Type :=
  Polynomial (ZMod (p ^ a)) ⧸ Ideal.span ({X ^ n - 1} : Set (Polynomial (ZMod (p ^ a))))

abbrev CycRinf (p n : ℕ) [Fact p.Prime] : Type :=
  Polynomial (PadicInt p) ⧸ Ideal.span ({X ^ n - 1} : Set (Polynomial (PadicInt p)))

/-- Theorem 2.1: the prime ideals of R = Z_q[X]/(X^n - 1), q = p^a or p-infinity. -/
def claim_1 : Prop :=
  (∀ (p n a : ℕ), p.Prime → 0 < n → 0 < a → ¬ p ∣ n →
    ∀ I : Ideal (CycR p a n),
      I.IsPrime ↔
        I = ⊥ ∨ I = ⊤ ∨
          ∃ π : Polynomial (ZMod (p ^ a)),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C (p : ZMod (p ^ a)))}) ∧
  (∀ (p n : ℕ) [Fact p.Prime], 0 < n → ¬ p ∣ n →
    ∀ I : Ideal (CycRinf p n),
      I.IsPrime ↔
        I = ⊥ ∨ I = ⊤ ∨
          (∃ π : Polynomial (PadicInt p),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π}) ∨
          ∃ π : Polynomial (PadicInt p),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C (p : PadicInt p))})

/-- Theorem 4.1: the primary ideals of R = Z_q[X]/(X^n - 1). -/
def claim_2 : Prop :=
  (∀ (p n a : ℕ), p.Prime → 0 < n → 0 < a → ¬ p ∣ n →
    ∀ I : Ideal (CycR p a n),
      I.IsPrimary ↔
        I = ⊥ ∨ I = ⊤ ∨
          (∃ π : Polynomial (ZMod (p ^ a)),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π}) ∨
          ∃ (π : Polynomial (ZMod (p ^ a))) (i : ℕ),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧ 1 ≤ i ∧ i < a ∧
              I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C ((p : ZMod (p ^ a)) ^ i))}) ∧
  (∀ (p n : ℕ) [Fact p.Prime], 0 < n → ¬ p ∣ n →
    ∀ I : Ideal (CycRinf p n),
      I.IsPrimary ↔
        I = ⊥ ∨ I = ⊤ ∨
          (∃ π : Polynomial (PadicInt p),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π}) ∨
          ∃ (π : Polynomial (PadicInt p)) (i : ℕ),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧ 1 ≤ i ∧
              I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C ((p : PadicInt p) ^ i))})

theorem aux_ne_zero (r : ZMod 3) :
    Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set (Polynomial (ZMod 3)))) (X - C r) ≠ 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  intro h0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  have hdeg : (X - C r).degree < (X ^ 2 - 1 : Polynomial (ZMod 3)).degree := by
    rw [Polynomial.degree_X_sub_C]
    have h2 : (X ^ 2 - 1 : Polynomial (ZMod 3)).degree = 2 := by
      simpa using Polynomial.degree_X_pow_sub_C (R := ZMod 3) (n := 2) (a := 1) (by norm_num)
    rw [h2]
    norm_num
  exact Polynomial.X_sub_C_ne_zero r (Polynomial.eq_zero_of_dvd_of_degree_lt h0 hdeg)

/-- The list in Theorem 2.1 contains (0); but (0) is not prime once X^n - 1 has two factors. -/
theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hI := h.1 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (⊥ : Ideal (CycR 3 1 2))
  have hP : Ideal.IsPrime (⊥ : Ideal (CycR 3 1 2)) := hI.2 (Or.inl rfl)
  have hxy :
      (Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set (Polynomial (ZMod 3)))) (X - 1 : Polynomial (ZMod 3))) *
        (Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set (Polynomial (ZMod 3)))) (X + 1 : Polynomial (ZMod 3))) = 0 := by
    rw [← map_mul]
    have hpoly : (X - 1 : Polynomial (ZMod 3)) * (X + 1) = X ^ 2 - 1 := by ring
    rw [hpoly]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Submodule.subset_span (Set.mem_singleton _))
  have hmem :
      (Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set (Polynomial (ZMod 3)))) (X - 1 : Polynomial (ZMod 3))) *
        (Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set (Polynomial (ZMod 3)))) (X + 1 : Polynomial (ZMod 3))) ∈ (⊥ : Ideal (CycR 3 1 2)) := by
    rw [Ideal.mem_bot]
    exact hxy
  rw [Ideal.isPrime_iff] at hP
  have hcases := hP.2 hmem
  rw [Ideal.mem_bot, Ideal.mem_bot] at hcases
  have hx : Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set (Polynomial (ZMod 3)))) (X - 1 : Polynomial (ZMod 3)) ≠ 0 := by
    have h1 : (X - 1 : Polynomial (ZMod 3)) = X - C 1 := by rw [Polynomial.C_1]
    rw [h1]
    exact aux_ne_zero 1
  have hy : Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set (Polynomial (ZMod 3)))) (X + 1 : Polynomial (ZMod 3)) ≠ 0 := by
    have h1 : (X + 1 : Polynomial (ZMod 3)) = X - C (-1) := by
      rw [map_neg, Polynomial.C_1]
      ring
    rw [h1]
    exact aux_ne_zero (-1)
  rcases hcases with h1 | h1
  exact hx h1
  exact hy h1
/-- The list in Theorem 4.1 contains (1); but the unit ideal is not primary. -/
theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hI := h.1 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (⊤ : Ideal (CycR 3 1 2))
  have hP : Ideal.IsPrimary (⊤ : Ideal (CycR 3 1 2)) := hI.2 (Or.inr (Or.inl rfl))
  rw [Ideal.isPrimary_iff] at hP
  exact hP.1 rfl

end Audit.A3746
