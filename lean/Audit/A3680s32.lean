import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3680s32

def NeighboursIn {K H : Type*} [DecidableEq K] [DecidableEq H]
    (Gamma : H → Finset K) (I : Finset K) (J : Finset H) : Finset H :=
  J.filter fun j => ∃ i ∈ I, i ∈ Gamma j
def GenPos {K H F : Type*} [Field F] (Gamma : H → Finset K) (cvec : H → K → F) : Prop :=
  ∀ (I : Finset K) (J : Finset H),
    (∃ f : K → H, (∀ i ∈ I, f i ∈ J ∧ i ∈ Gamma (f i)) ∧
      (∀ a ∈ I, ∀ b ∈ I, f a = f b → a = b)) →
    LinearIndependent F (fun j : J => fun i : I => cvec j.1 i.1)
def claim_1 : Prop :=
  ∀ {K H F : Type*} [Field F] [DecidableEq K] [DecidableEq H],
    ∀ (Gamma : H → Finset K) (cvec : H → K → F),
      GenPos Gamma cvec →
      ∀ (I : Finset K) (J : Finset H) (j0 : H),
        j0 ∈ J →
        (∀ j ∈ J, ∃ i ∈ I, i ∈ Gamma j) →
        (∀ I' : Finset K, I' ⊆ I →
          I'.card < (NeighboursIn Gamma I' J).card) →
        (∃ i ∈ I, cvec j0 i ≠ 0) →
        ∃ (Jp : Finset H) (Jpp : Finset H) (mu : H → F),
          Jp = J \ {j0} ∧
          Jpp ⊆ Jp ∧
          Jpp.card = I.card ∧
          LinearIndependent F (fun j : Jpp => fun i : I => cvec j.1 i.1) ∧
          (∃ j ∈ Jpp, mu j ≠ 0) ∧
          ∀ i ∈ I, cvec j0 i = ∑ j ∈ Jpp, mu j * cvec j i

end Audit.A3680s32
