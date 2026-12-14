import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s51

def IsSystematicCode {n k : ℕ} {F : Type*} [Field F] (pt : Fin n → Fin k → F) : Prop :=
  ∃ I : Finset (Fin n),
    I.card = k ∧
    LinearIndependent F (fun i : I => pt i.1) ∧
    Submodule.span F (Set.range pt) = ⊤
def claim_1 : Prop :=
  ∀ {n k r d : ℕ} {F : Type*} [Field F] [DecidableEq (Fin n)],
    ∀ (pt : Fin n → Fin k → F) (loc : (Fin k → F) → ℕ),
      IsSystematicCode pt →
      r < d + 3 →
      r < k →
      r ∣ k →
      n = k + k / r + d - 2 →
      ∃ (I Cp Cpp : Finset (Fin n)),
        Disjoint I Cp ∧ Disjoint I Cpp ∧ Disjoint Cp Cpp ∧
        I ∪ Cp ∪ Cpp = Finset.univ ∧
        (∀ c ∈ I ∪ Cp, loc (pt c) = r) ∧
        (∀ c ∈ Cpp, loc (pt c) > r)

end Audit.A3663s51
