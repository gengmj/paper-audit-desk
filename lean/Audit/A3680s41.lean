import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3680s41

def suppFinset {n : ℕ} {F : Type*} [Field F] [DecidableEq F] (v : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i ≠ 0

def isKCore {n : ℕ} {F : Type*} [Field F] [DecidableEq F] (L : Submodule F (Fin n → F)) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ L, ¬ suppFinset v ⊆ S

def isGenMatrix {n m : ℕ} {F : Type*} [Field F] (G : Matrix (Fin m) (Fin n) F) (M : Submodule F (Fin n → F)) : Prop :=
  LinearIndependent F (fun i => G i) ∧ Submodule.span F (Set.range fun i => G i) = M

def columnsIndependent {n m : ℕ} {F : Type*} [Field F] (G : Matrix (Fin m) (Fin n) F) (T : Finset (Fin n)) : Prop :=
  LinearIndependent F (fun i : T => fun r => G r i.1)

def isInfoSet {n m : ℕ} {F : Type*} [Field F] (G : Matrix (Fin m) (Fin n) F) (T : Finset (Fin n)) : Prop :=
  T.card = m ∧ columnsIndependent G T

def claim_1 : Prop :=
  ∀ {n : ℕ} {F : Type*} [Field F] [DecidableEq F] (L M : Submodule F (Fin n → F)),
    (∀ v, v ∈ M ↔ ∀ u ∈ L, ∑ i, u i * v i = 0) →
    ∀ {m k : ℕ} (G : Matrix (Fin m) (Fin n) F), m = Module.finrank F M → isGenMatrix G M →
    ∀ S : Finset (Fin n), S.card = k →
      (isKCore L S ↔ ∃ T : Finset (Fin n), isInfoSet G T ∧ S ⊆ T) ∧
      ((∃ T : Finset (Fin n), isInfoSet G T ∧ S ⊆ T) ↔ columnsIndependent G S) ∧
      (isKCore L S ↔ columnsIndependent G S)

end Audit.A3680s41
