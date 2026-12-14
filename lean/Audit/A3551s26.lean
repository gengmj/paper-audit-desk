import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s26

noncomputable def densB (r n : ℕ) (G : Finset (Finset (Fin n))) : ℝ :=
  (G.card : ℝ) / (Nat.choose n r : ℝ)
def interCardB (n : ℕ) (G : Finset (Finset (Fin n))) (A : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact (Finset.univ.filter (fun t : Finset (Fin n) => t.card = 1 ∧ ∀ S ∈ A, Disjoint t S ∧ (t ∪ S) ∈ G)).card
def typicalB (n r h : ℕ) (c : ℝ) (G : Finset (Finset (Fin n))) : Prop :=
  ∀ A : Finset (Finset (Fin n)), (∀ S ∈ A, S.card = r - 1) → A.card ≤ h →
    (interCardB n G A : ℝ) ≤ (densB r n G) ^ A.card * (n : ℝ) + (A.card : ℝ) * c * (densB r n G) ^ A.card * (n : ℝ) ∧
    (densB r n G) ^ A.card * (n : ℝ) - (A.card : ℝ) * c * (densB r n G) ^ A.card * (n : ℝ) ≤ (interCardB n G A : ℝ)
def completeB (n r : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun e : Finset (Fin n) => e.card = r)
def embSetB (n m : ℕ) (G : Finset (Finset (Fin n))) (H : Finset (Finset (Fin m))) (F : Finset (Fin m)) (φ : Fin m → Fin n) : Finset (Fin m → Fin n) := by
  classical
  exact Finset.univ.filter (fun ψ : Fin m → Fin n => Function.Injective ψ ∧ (∀ x ∈ F, ψ x = φ x) ∧ ∀ f ∈ H, ¬ f ⊆ F → Finset.image ψ f ∈ G)
def tBoundedB (n r : ℕ) (T : ℝ) (J : Finset (Fin n) → ℤ) : Prop :=
  ∀ f : Finset (Fin n), f.card = r - 1 →
    (∑ e ∈ (completeB n r).filter (fun e => f ⊆ e), (|J e| : ℝ)) < T * (n : ℝ)
def plPlusB (q n : ℕ) (Φ : Finset (Fin n) → ℤ) : Finset (Fin n) → ℤ :=
  fun e => ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset (Fin n) => Q'.card = q ∧ e ⊆ Q' ∧ 0 < Φ Q'), Φ Q'
def plMinusB (q n : ℕ) (Φ : Finset (Fin n) → ℤ) : Finset (Fin n) → ℤ :=
  fun e => ∑ Q' ∈ Finset.univ.filter (fun Q' : Finset (Fin n) => Q'.card = q ∧ e ⊆ Q' ∧ Φ Q' < 0), (-Φ Q')
def boundedWrtB (n r s : ℕ) (T : ℝ) (L : Finset (Finset (Fin n))) (J : Finset (Fin n) → ℤ) : Prop :=
  ∀ (m : ℕ) (Htot : Finset (Finset (Fin m))) (e : Finset (Fin m)) (F : Finset (Fin m)) (φ : Fin m → Fin n),
    (∀ f ∈ Htot, f.card = r) →
    F ⊆ (Htot \ {e}).biUnion id →
    (∀ x ∈ F, ∀ y ∈ F, φ x = φ y → x = y) →
    Htot.card ≤ s →
    e ∈ Htot →
    ¬ e ⊆ F →
    (∑ ψ ∈ embSetB n m L (Htot \ {e}) F φ, (|J (Finset.image ψ e)| : ℝ)) <
      T * (densB r n L) ^ ((Htot \ {e}).filter (fun f => ¬ f ⊆ F)).card * (n : ℝ) ^ (((Htot \ {e}).biUnion id \ F).card)
def claim_1 : Prop :=
  ∀ q : ℕ, ∃ n0 : ℕ, ∀ (r n : ℕ), 1 ≤ r → r < q → n0 < n →
    ∀ (T c : ℝ) (J : Finset (Fin n) → ℤ) (L : Finset (Finset (Fin n))),
      tBoundedB n r T J →
      L ⊆ completeB n r →
      typicalB n r (Nat.choose q r) c L →
      boundedWrtB n r (Nat.choose q r) T L J →
      ∃ (J' : Finset (Fin n) → ℤ) (Φ : Finset (Fin n) → ℤ),
        (∀ e : Finset (Fin n), e ∉ L → J' e = 0) ∧
        (∀ e : Finset (Fin n), e.card ≠ r → J' e = 0) ∧
        (∀ e : Finset (Fin n), e.card = r →
          (∑ Q' ∈ Finset.univ.filter (fun Q' : Finset (Fin n) => Q'.card = q ∧ e ⊆ Q'), Φ Q') = J e - J' e) ∧
        tBoundedB n r (((q : ℝ) ^ q) * T) J' ∧
        tBoundedB n r (((q : ℝ) ^ q) * T) (plPlusB q n Φ) ∧
        tBoundedB n r (((q : ℝ) ^ q) * T) (plMinusB q n Φ)

end Audit.A3551s26
