import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s39

def claim_1 : Prop :=
  ∀ {n k r : ℕ} {F : Type*} [Field F] [DecidableEq (Fin n)] [DecidableEq (Fin k)],
    ∀ (pt : Fin n → Fin k → F) (loc : (Fin k → F) → ℕ),
    ∀ (I Cp Cpp : Finset (Fin n)) (R : Fin (k / r) → Finset (Fin n)),
      (Pairwise fun a b => Disjoint (R a) (R b)) →
      (∀ x ∈ I ∪ Cp, ∃! j : Fin (k / r), x ∈ R j) →
      ∀ cpp ∈ Cpp,
        ∃ L : Finset (Fin n),
          L.card = loc (pt cpp) ∧ pt cpp = ∑ i ∈ L, pt i

end Audit.A3663s39
