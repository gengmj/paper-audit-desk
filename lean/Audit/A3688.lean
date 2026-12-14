import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3688

variable {E : Type*} [AddCommGroup E]

theorem elimination_abstract
    (f g : E → ℝ) (lam : ℝ)
    (hlam : 0 ≤ lam)
    (htri_g : ∀ x y : E, g (x + y) ≤ g x + g y)
    (L0 S0 Sp : E)
    (hsplit : g S0 = g Sp + g (S0 - Sp))
    (hopt : ∀ L S : E, L + S = L0 + S0 → f L + lam * g S ≥ f L0 + lam * g S0)
    (huniq : ∀ L S : E, L + S = L0 + S0 →
      f L + lam * g S = f L0 + lam * g S0 → L = L0 ∧ S = S0) :
    (∀ L S : E, L + S = L0 + Sp → f L + lam * g S ≥ f L0 + lam * g Sp) ∧
    (∀ L S : E, L + S = L0 + Sp →
      f L + lam * g S = f L0 + lam * g Sp → L = L0 ∧ S = Sp) := by
  have aux : ∀ L S : E, L + S = L0 + Sp →
      f L + lam * g (S + (S0 - Sp)) ≥ f L0 + lam * g S0 := by
    intro L S hLS
    apply hopt L (S + (S0 - Sp))
    rw [← add_assoc, hLS]
    abel
  constructor
  · intro L S hLS
    have htri := htri_g S (S0 - Sp)
    have htri' : g (S + (S0 - Sp)) - g (S0 - Sp) ≤ g S := by linarith
    have hmul := mul_le_mul_of_nonneg_left htri' hlam
    have ha := aux L S hLS
    rw [hsplit] at ha
    linarith
  · intro L S hLS heq
    have htri := htri_g S (S0 - Sp)
    have htri' : g (S + (S0 - Sp)) - g (S0 - Sp) ≤ g S := by linarith
    have hmul := mul_le_mul_of_nonneg_left htri' hlam
    have ha := aux L S hLS
    rw [hsplit] at ha
    have heqopt : f L + lam * g (S + (S0 - Sp)) = f L0 + lam * g S0 := by
      rw [hsplit]
      linarith
    have hres := huniq L (S + (S0 - Sp)) (by rw [← add_assoc, hLS]; abel) heqopt
    refine ⟨hres.1, ?_⟩
    calc
      S = (S + (S0 - Sp)) - (S0 - Sp) := by abel
      _ = S0 - (S0 - Sp) := by rw [hres.2]
      _ = Sp := by abel

noncomputable def nuclearNorm (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.symm.toLinearMap.comp ((Matrix.toLin' A).comp e.toLinearMap)
  T.singularValues.sum (fun _ s => s)

def l1norm (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, |A i j|

lemma l1norm_add_le (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    l1norm n (A + B) ≤ l1norm n A + l1norm n B := by
  unfold l1norm
  calc
    (∑ i, ∑ j, |(A + B) i j|) ≤ ∑ i, ∑ j, (|A i j| + |B i j|) := by
      gcongr with i hi j hj
      simpa using abs_add_le (A i j) (B i j)
    _ = (∑ i, ∑ j, |A i j|) + (∑ i, ∑ j, |B i j|) := by
      simp_rw [Finset.sum_add_distrib]

lemma l1norm_trim (n : ℕ) (S0 Sp : Matrix (Fin n) (Fin n) ℝ)
    (hv : ∀ i j, Sp i j ≠ 0 → S0 i j = Sp i j) :
    l1norm n S0 = l1norm n Sp + l1norm n (S0 - Sp) := by
  classical
  unfold l1norm
  calc
    (∑ i, ∑ j, |S0 i j|) = ∑ i, ∑ j, (|Sp i j| + |(S0 - Sp) i j|) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : Sp i j = 0
      · simp [h]
      · have hvij := hv i j h
        simp [hvij]
    _ = (∑ i, ∑ j, |Sp i j|) + (∑ i, ∑ j, |(S0 - Sp) i j|) := by
      simp_rw [Finset.sum_add_distrib]

def claim_1 : Prop :=
  ∀ (n : ℕ) (L0 S0 Sp : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ),
    0 ≤ lam →
    (∀ i j, Sp i j ≠ 0 → S0 i j = Sp i j) →
    (∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = L0 + S0 →
      nuclearNorm n L + lam * l1norm n S ≥ nuclearNorm n L0 + lam * l1norm n S0) →
    (∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = L0 + S0 →
      nuclearNorm n L + lam * l1norm n S = nuclearNorm n L0 + lam * l1norm n S0 →
        L = L0 ∧ S = S0) →
    (∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = L0 + Sp →
      nuclearNorm n L + lam * l1norm n S ≥ nuclearNorm n L0 + lam * l1norm n Sp) ∧
    (∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = L0 + Sp →
      nuclearNorm n L + lam * l1norm n S = nuclearNorm n L0 + lam * l1norm n Sp →
        L = L0 ∧ S = Sp)

theorem prove_claim_1 : claim_1 := by
  intro n L0 S0 Sp lam hlam hv hopt huniq
  exact elimination_abstract (nuclearNorm n) (l1norm n) lam hlam
    (l1norm_add_le n) L0 S0 Sp (l1norm_trim n S0 Sp hv) hopt huniq

end Audit.A3688
