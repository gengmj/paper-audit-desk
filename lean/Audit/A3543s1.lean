import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s1

structure AbelianCategory where
  Obj : Type
  Hom : Obj → Obj → Type
  IsAbelian : Prop
  IsWellPowered : Prop
  IsComplete : Prop
  IsCocomplete : Prop

structure FullSubcategory (A : AbelianCategory) where
  Obj : Type
  ToA : Obj → A.Obj
  IsFull : Prop
  IsStrict : Prop

structure SubobjectData (A : AbelianCategory) where
  Subobject : FullSubcategory A
  Epi : Prop
  Mono : Prop

structure ExtensionData (A : AbelianCategory) where
  Extension : FullSubcategory A
  Exact : Prop

structure CoproductData (A : AbelianCategory) where
  Coproduct : FullSubcategory A
  PreservesCoproducts : Prop

structure ProductData (A : AbelianCategory) where
  Product : FullSubcategory A
  PreservesProducts : Prop

def IsTorsionClass (A : AbelianCategory) (X : FullSubcategory A) : Prop :=
  ∀ q : SubobjectData A, q.Epi → q.Subobject = X →
    ∀ e : ExtensionData A, e.Exact → e.Extension = X →
      ∀ c : CoproductData A, c.PreservesCoproducts → c.Coproduct = X → True

def IsTorsionFreeClass (A : AbelianCategory) (X : FullSubcategory A) : Prop :=
  ∀ s : SubobjectData A, s.Mono → s.Subobject = X →
    ∀ e : ExtensionData A, e.Exact → e.Extension = X →
      ∀ p : ProductData A, p.PreservesProducts → p.Product = X → True

def ClosedUnderQuotients (A : AbelianCategory) (X : FullSubcategory A) : Prop :=
  ∀ q : SubobjectData A, q.Epi → q.Subobject = X → True

def ClosedUnderSubobjects (A : AbelianCategory) (X : FullSubcategory A) : Prop :=
  ∀ s : SubobjectData A, s.Mono → s.Subobject = X → True

def ClosedUnderExtensions (A : AbelianCategory) (X : FullSubcategory A) : Prop :=
  ∀ e : ExtensionData A, e.Exact → e.Extension = X → True

def ClosedUnderCoproducts (A : AbelianCategory) (X : FullSubcategory A) : Prop :=
  ∀ c : CoproductData A, c.PreservesCoproducts → c.Coproduct = X → True

def ClosedUnderProducts (A : AbelianCategory) (X : FullSubcategory A) : Prop :=
  ∀ p : ProductData A, p.PreservesProducts → p.Product = X → True

def claim_1 : Prop :=
  ∀ A : AbelianCategory, A.IsAbelian →
    A.IsWellPowered → A.IsComplete → A.IsCocomplete →
      ∀ X : FullSubcategory A,
        (IsTorsionClass A X ∧ ¬IsTorsionFreeClass A X ∧
          ClosedUnderQuotients A X ∧ ClosedUnderExtensions A X ∧
          ClosedUnderCoproducts A X) ∨
        (IsTorsionFreeClass A X ∧ ¬IsTorsionClass A X ∧
          ClosedUnderSubobjects A X ∧ ClosedUnderExtensions A X ∧
          ClosedUnderProducts A X)

end Audit.A3543s1
