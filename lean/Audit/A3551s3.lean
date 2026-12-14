import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s3

def completeC (n r : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun e : Finset (Fin n) => e.card = r)
def embHitsC (n m r : ℕ) (J : Finset (Finset (Fin n))) (H : Finset (Finset (Fin m))) (F : Finset (Fin m)) (φ : Fin m → Fin n) : Finset (Fin m → Fin n) := by
  classical
  exact Finset.univ.filter (fun ψ : Fin m → Fin n => Function.Injective ψ ∧ (∀ x ∈ F, ψ x = φ x) ∧ (∀ f ∈ H, ¬ f ⊆ F → Finset.image ψ f ∈ completeC n r) ∧ ∃ f ∈ H, ¬ f ⊆ F ∧ Finset.image ψ f ∈ J)
def cBoundedC (n r : ℕ) (c : ℝ) (J : Finset (Finset (Fin n))) : Prop :=
  ∀ f : Finset (Fin n), f.card = r - 1 →
    ((J.filter (fun e => f ⊆ e)).card : ℝ) < c * (n : ℝ)
def claim_1 : Prop :=
  ∀ (n r m : ℕ) (c : ℝ) (H : Finset (Finset (Fin m))) (F : Finset (Fin m)) (φ : Fin m → Fin n) (J : Finset (Finset (Fin n))),
    1 ≤ r →
    (∀ e ∈ H, e.card = r) →
    F ⊆ H.biUnion id →
    (∀ x ∈ F, ∀ y ∈ F, φ x = φ y → x = y) →
    J ⊆ completeC n r →
    cBoundedC n r c J →
    ((embHitsC n m r J H F φ).card : ℝ) <
      c * (((H.filter (fun f => ¬ f ⊆ F)).card : ℝ)) * (n : ℝ) ^ ((H.biUnion id \ F).card)

end Audit.A3551s3
