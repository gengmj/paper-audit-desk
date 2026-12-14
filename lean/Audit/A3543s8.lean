import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s8

/-- Abstract abelian category placeholder -/
structure AbCat where
  carrier : Type

/-- Equivalence classes of recollements of an abelian category (abstract) -/
structure EquivClassRecollementAb (C : AbCat) where

/-- Strong TTF-triples in an abelian category (abstract) -/
structure StrongTTFTripleAb (C : AbCat) where

/-- Bilocalising TTF-classes of an abelian category (abstract) -/
structure BilocalisingTTFClassAb (C : AbCat) where

/-- Bilocalising Serre subcategories of an abelian category (abstract) -/
structure BilocalisingSerreSubAb (C : AbCat) where

/-- Theorem 4.3: Let A be an abelian category. The following are in bijection:
(i) Equivalence classes of recollements of abelian categories R(B,A,C);
(ii) Strong TTF-triples (X,Y,Z) in A;
(iii) Bilocalising TTF-classes Y of A;
(iv) Bilocalising Serre subcategories Y of A. -/
def claim_1 : Prop :=
  ∀ (A : AbCat),
    Nonempty (Equiv (EquivClassRecollementAb A) (StrongTTFTripleAb A)) ∧
    Nonempty (Equiv (StrongTTFTripleAb A) (BilocalisingTTFClassAb A)) ∧
    Nonempty (Equiv (BilocalisingTTFClassAb A) (BilocalisingSerreSubAb A))

end Audit.A3543s8
