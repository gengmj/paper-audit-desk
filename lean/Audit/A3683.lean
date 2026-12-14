import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3683

open scoped BigOperators

/- Proposition prop:per-rank-1: for any v in C^n, per(v v^dagger) = n! * prod |v_i|^2. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℂ),
    Matrix.permanent (fun i j => v i * star (v j)) =
      (Nat.factorial n : ℂ) * ∏ i, (Complex.normSq (v i) : ℂ)

theorem prove_claim_1 : claim_1 := by
  intro n v
  simp only [Matrix.permanent]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i, (v (σ i) * star (v i))) = (∏ i, (Complex.normSq (v i) : ℂ)) := by
    intro σ
    calc
      (∏ i, (v (σ i) * star (v i))) = (∏ i, v (σ i)) * (∏ i, star (v i)) := by
        rw [Finset.prod_mul_distrib]
      _ = (∏ i, v i) * (∏ i, star (v i)) := by
        congr 1
        simpa using (Equiv.Perm.prod_comp σ Finset.univ v)
      _ = ∏ i, (v i * star (v i)) := by
        rw [Finset.prod_mul_distrib]
      _ = ∏ i, (Complex.normSq (v i) : ℂ) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [Complex.mul_conj, Complex.normSq]
  simp_rw [hterm]
  rw [Finset.sum_const]
  simp [Fintype.card_perm]

/- Proposition prop:approx-asymptotics: for every positive integer r,
   1/(2r) < gamma - L_r < (r+2)/(2r(r+1)), where L_r = H_{r-1} - log r,
   H_n is the n-th harmonic number and gamma is Euler's constant. -/
def claim_2 : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ((1 : ℝ) / (2 * r) <
        Real.eulerMascheroniConstant - ((harmonic (r - 1) : ℝ) - Real.log r)) ∧
    (Real.eulerMascheroniConstant - ((harmonic (r - 1) : ℝ) - Real.log r) <
        (r + 2 : ℝ) / (2 * r * (r + 1)))

end Audit.A3683
