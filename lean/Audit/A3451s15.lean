import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s15

structure SkM where
  Ob : Type
  Hom : Ob → Ob → Type
  idm : ∀ X : Ob, Hom X X
  compm : ∀ {X Y Z : Ob}, Hom Y Z → Hom X Y → Hom X Z
  tens : Ob → Ob → Ob
  tensHom : ∀ {X Y X' Y' : Ob}, Hom X X' → Hom Y Y' → Hom (tens X Y) (tens X' Y')
  unit : Ob
  gamma : ∀ L M N : Ob, Hom (tens L (tens M N)) (tens (tens L M) N)
  eta : ∀ M : Ob, Hom M (tens unit M)
  eps : ∀ M : Ob, Hom (tens M unit) M
  comp_id : ∀ {X Y : Ob} (f : Hom X Y), compm f (idm X) = f
  id_comp : ∀ {X Y : Ob} (f : Hom X Y), compm (idm Y) f = f
  comp_assoc : ∀ {X Y Z W : Ob} (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y), compm h (compm g f) = compm (compm h g) f
  tens_id : ∀ X Y : Ob, tensHom (idm X) (idm Y) = idm (tens X Y)
  tens_comp : ∀ {X Y X' Y' X'' Y'' : Ob} (g : Hom X' X'') (f : Hom X X') (h : Hom Y' Y'') (k : Hom Y Y'), tensHom (compm g f) (compm h k) = compm (tensHom g h) (tensHom f k)
def IsRightMon (S : SkM) : Prop :=
  (∀ K L M N : S.Ob, S.compm (S.compm (S.tensHom (S.gamma K L M) (S.idm N)) (S.gamma K (S.tens L M) N)) (S.tensHom (S.idm K) (S.gamma L M N)) = S.compm (S.gamma (S.tens K L) M N) (S.gamma K L (S.tens M N))) ∧
  (∀ M N : S.Ob, S.compm (S.gamma S.unit M N) (S.eta (S.tens M N)) = S.tensHom (S.eta M) (S.idm N)) ∧
  (∀ M N : S.Ob, S.compm (S.eps (S.tens M N)) (S.gamma M N S.unit) = S.tensHom (S.idm M) (S.eps N)) ∧
  (∀ M N : S.Ob, S.compm (S.compm (S.tensHom (S.eps M) (S.idm N)) (S.gamma M S.unit N)) (S.tensHom (S.idm M) (S.eta N)) = S.idm (S.tens M N)) ∧
  (S.compm (S.eps S.unit) (S.eta S.unit) = S.idm S.unit)
structure Endo (S : SkM) where
  objFun : S.Ob → S.Ob
  homFun : ∀ {X Y : S.Ob}, S.Hom X Y → S.Hom (objFun X) (objFun Y)
  map_id : ∀ X : S.Ob, homFun (S.idm X) = S.idm (objFun X)
  map_comp : ∀ {X Y Z : S.Ob} (g : S.Hom Y Z) (f : S.Hom X Y), homFun (S.compm g f) = S.compm (homFun g) (homFun f)
def MonadLaws (S : SkM) (T : Endo S) (mu : ∀ X : S.Ob, S.Hom (T.objFun (T.objFun X)) (T.objFun X)) (eta : ∀ X : S.Ob, S.Hom X (T.objFun X)) : Prop :=
  (∀ {X Y : S.Ob} (f : S.Hom X Y), S.compm (mu Y) (T.homFun (T.homFun f)) = S.compm (T.homFun f) (mu X)) ∧
  (∀ {X Y : S.Ob} (f : S.Hom X Y), S.compm (T.homFun f) (eta X) = S.compm (eta Y) f) ∧
  (∀ X : S.Ob, S.compm (mu X) (T.homFun (mu X)) = S.compm (mu X) (mu (T.objFun X))) ∧
  (∀ X : S.Ob, S.compm (mu X) (T.homFun (eta X)) = S.idm (T.objFun X)) ∧
  (∀ X : S.Ob, S.compm (mu X) (eta (T.objFun X)) = S.idm (T.objFun X))
structure OpStruct (S : SkM) (O : Endo S) where
  O2 : ∀ M N : S.Ob, S.Hom (O.objFun (S.tens M N)) (S.tens (O.objFun M) (O.objFun N))
  O0 : S.Hom (O.objFun S.unit) S.unit
structure FusionStruct (S : SkM) (O : Endo S) where
  h : ∀ M N : S.Ob, S.Hom (O.objFun (S.tens M (O.objFun N))) (S.tens (O.objFun M) (O.objFun N))
  O0 : S.Hom (O.objFun S.unit) S.unit
def OpLaws (S : SkM) (O : Endo S) (mu : ∀ X : S.Ob, S.Hom (O.objFun (O.objFun X)) (O.objFun X)) (eta : ∀ X : S.Ob, S.Hom X (O.objFun X)) (x : OpStruct S O) : Prop :=
  (∀ L M N : S.Ob, S.compm (S.gamma (O.objFun L) (O.objFun M) (O.objFun N)) (S.compm (S.tensHom (S.idm (O.objFun L)) (x.O2 M N)) (x.O2 L (S.tens M N))) = S.compm (S.compm (S.tensHom (x.O2 L M) (S.idm (O.objFun N))) (x.O2 (S.tens L M) N)) (O.homFun (S.gamma L M N))) ∧
  (∀ N : S.Ob, S.compm (S.compm (S.tensHom x.O0 (S.idm (O.objFun N))) (x.O2 S.unit N)) (O.homFun (S.eta N)) = S.eta (O.objFun N)) ∧
  (∀ M : S.Ob, S.compm (S.compm (S.eps (O.objFun M)) (S.tensHom (S.idm (O.objFun M)) x.O0)) (x.O2 M S.unit) = O.homFun (S.eps M)) ∧
  (∀ M N : S.Ob, S.compm (S.compm (S.tensHom (mu M) (mu N)) (x.O2 (O.objFun M) (O.objFun N))) (O.homFun (x.O2 M N)) = S.compm (x.O2 M N) (mu (S.tens M N))) ∧
  (S.compm x.O0 (mu S.unit) = S.compm x.O0 (O.homFun x.O0)) ∧
  (∀ M N : S.Ob, S.compm (x.O2 M N) (eta (S.tens M N)) = S.tensHom (eta M) (eta N)) ∧
  (S.compm x.O0 (eta S.unit) = S.idm S.unit)
def FusionLaws (S : SkM) (O : Endo S) (mu : ∀ X : S.Ob, S.Hom (O.objFun (O.objFun X)) (O.objFun X)) (eta : ∀ X : S.Ob, S.Hom X (O.objFun X)) (y : FusionStruct S O) : Prop :=
  (∀ M N : S.Ob, S.compm (S.tensHom (S.idm (O.objFun M)) (mu N)) (y.h M (O.objFun N)) = S.compm (y.h M N) (O.homFun (S.tensHom (S.idm M) (mu N)))) ∧
  (∀ L M N : S.Ob, S.compm (S.compm (S.tensHom (y.h L M) (S.idm (O.objFun N))) (y.h (S.tens L (O.objFun M)) N)) (S.compm (O.homFun (S.gamma L (O.objFun M) (O.objFun N))) (O.homFun (S.tensHom (S.idm L) (y.h M N)))) = S.compm (S.compm (S.gamma (O.objFun L) (O.objFun M) (O.objFun N)) (S.tensHom (S.idm (O.objFun L)) (y.h M N))) (y.h L (S.tens M (O.objFun N)))) ∧
  (∀ M N : S.Ob, S.compm (y.h M N) (eta (S.tens M (O.objFun N))) = S.tensHom (eta M) (S.idm (O.objFun N))) ∧
  (∀ N : S.Ob, S.compm (S.compm (S.tensHom y.O0 (S.idm (O.objFun N))) (y.h S.unit N)) (O.homFun (S.eta (O.objFun N))) = S.compm (S.eta (O.objFun N)) (mu N)) ∧
  (∀ M : S.Ob, S.compm (S.compm (S.eps (O.objFun M)) (S.tensHom (S.idm (O.objFun M)) y.O0)) (y.h M S.unit) = S.compm (O.homFun (S.eps M)) (O.homFun (S.tensHom (S.idm M) y.O0))) ∧
  (∀ M N : S.Ob, S.compm (S.compm (S.tensHom (mu M) (S.idm (O.objFun N))) (y.h (O.objFun M) N)) (O.homFun (y.h M N)) = S.compm (y.h M N) (mu (S.tens M (O.objFun N)))) ∧
  (S.compm y.O0 (eta S.unit) = S.idm S.unit)
def claim_1 : Prop :=
  ∀ (S : SkM), IsRightMon S → ∀ (O : Endo S) (mu : ∀ X : S.Ob, S.Hom (O.objFun (O.objFun X)) (O.objFun X)) (eta : ∀ X : S.Ob, S.Hom X (O.objFun X)), MonadLaws S O mu eta →
    ∃ e : {x : OpStruct S O // OpLaws S O mu eta x} ≃ {y : FusionStruct S O // FusionLaws S O mu eta y},
      (∀ x : {x : OpStruct S O // OpLaws S O mu eta x}, (e x).1.h = fun M N => S.compm (S.tensHom (S.idm (O.objFun M)) (mu N)) (x.1.O2 M (O.objFun N))) ∧
      (∀ y : {y : FusionStruct S O // FusionLaws S O mu eta y}, (e.symm y).1.O2 = fun M N => S.compm (y.1.h M N) (O.homFun (S.tensHom (S.idm M) (eta N)))) ∧
      (∀ x : {x : OpStruct S O // OpLaws S O mu eta x}, (e x).1.O0 = x.1.O0) ∧
      (∀ y : {y : FusionStruct S O // FusionLaws S O mu eta y}, (e.symm y).1.O0 = y.1.O0)

end Audit.A3451s15
