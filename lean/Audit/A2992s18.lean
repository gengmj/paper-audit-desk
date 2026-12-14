import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2992s18

def weightAt {ι : Type*} [Fintype ι] {F : Type*} [Zero F] [DecidableEq F]
    (v : ι → F) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def HasMinDistance {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [DecidableEq F] (C : Submodule F (ι → F)) (d : ℕ) : Prop :=
  (∀ v ∈ C, v ≠ 0 → d ≤ weightAt v) ∧ ∃ v ∈ C, v ≠ 0 ∧ weightAt v = d

def hermitianDual {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [DecidableEq F] (q : ℕ) (C : Submodule F (ι → F)) :
    Submodule F (ι → F) :=
  ⨅ (w : ι → F) (_ : w ∈ C),
    LinearMap.ker (∑ i : ι, ((w i) ^ q) • LinearMap.proj i)

noncomputable def hermitianHullDim {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] [DecidableEq F] (q : ℕ)
    (C : Submodule F (ι → F)) : ℕ :=
  Module.finrank F ↥(C ⊓ hermitianDual q C)

def MDSClassicalCode {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [DecidableEq F] (C : Submodule F (ι → F)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧ HasMinDistance C d

def EAQECCMDSExists (n k d c : ℤ) : Prop :=
  ∃ (N K D C : ℤ), N = n ∧ K = k ∧ D = d ∧ C = c ∧ n + c - k = 2 * (d - 1)

def claim_1 : Prop :=
  ∀ (q n k : ℕ),
    IsPrimePow q →
    2 < q →
    (∃ r : ℕ,
      1 ≤ r ∧ r ≤ q + 1 ∧
      (n = (q - 1) * r ∨ n = (q - 1) * r + 1) ∧ Nat.gcd n q = 1) →
    1 ≤ k →
    k < q - 1 →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F = q ^ 2 →
      ∃ (C₁ C₂ : Submodule F (Fin n → F)),
        MDSClassicalCode C₁ k (n - k + 1) ∧
        MDSClassicalCode C₂ (n - k) (k + 1) ∧
        hermitianHullDim q C₁ = k - 1 ∧
        EAQECCMDSExists (n : ℤ) 1 ((n : ℤ) - (k : ℤ) + 1)
          ((n : ℤ) - 2 * (k : ℤ) + 1) ∧
        EAQECCMDSExists (n : ℤ) ((n : ℤ) - 2 * (k : ℤ) + 1)
          ((k : ℤ) + 1) 1

end Audit.A2992s18
