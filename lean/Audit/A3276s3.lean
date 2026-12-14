import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s3

def IsIsolatingK {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, v ∉ S → (∀ u ∈ S, ¬ G.Adj u v) →
    Set.ncard {w : Fin n | G.Adj v w ∧ w ∉ S ∧ (∀ u ∈ S, ¬ G.Adj u w)} ≤ k

noncomputable def iotaK {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset (Fin n), IsIsolatingK k G S ∧ S.card = m}

def claim_1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → k ≤ n - 1 →
    iotaK k (⊤ᶜ : SimpleGraph (Fin n)) = 0 ∧ iotaK k (⊤ : SimpleGraph (Fin n)) = 1

end Audit.A3276s3
