import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s6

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
structure EObj (S : SkM) where
  obj : S.Ob
  lam : S.Hom S.unit S.unit → S.Hom obj obj
  lam_id : lam (S.idm S.unit) = S.idm obj
  lam_comp : ∀ r s : S.Hom S.unit S.unit, lam (S.compm s r) = S.compm (lam s) (lam r)
def unitE (S : SkM) : EObj S where
  obj := S.unit
  lam := fun r => r
  lam_id := rfl
  lam_comp := fun r s => rfl
def EHom (S : SkM) (A B : EObj S) : Type :=
  {t : S.Hom A.obj B.obj // ∀ r : S.Hom S.unit S.unit, S.compm t (A.lam r) = S.compm (B.lam r) t}
def idE (S : SkM) (A : EObj S) : EHom S A A :=
  ⟨S.idm A.obj, fun r => by rw [S.id_comp, S.comp_id]⟩
def compE (S : SkM) {A B C : EObj S} (g : EHom S B C) (f : EHom S A B) : EHom S A C :=
  ⟨S.compm g.1 f.1, fun r => by
    calc S.compm (S.compm g.1 f.1) (A.lam r) = S.compm g.1 (S.compm f.1 (A.lam r)) := (S.comp_assoc g.1 f.1 (A.lam r)).symm
      _ = S.compm g.1 (S.compm (B.lam r) f.1) := by rw [f.2 r]
      _ = S.compm (S.compm g.1 (B.lam r)) f.1 := S.comp_assoc g.1 (B.lam r) f.1
      _ = S.compm (S.compm (C.lam r) g.1) f.1 := by rw [g.2 r]
      _ = S.compm (C.lam r) (S.compm g.1 f.1) := (S.comp_assoc (C.lam r) g.1 f.1).symm⟩
def rhoOf (S : SkM) (K L : EObj S) (r : S.Hom S.unit S.unit) : S.Hom (S.tens K.obj L.obj) (S.tens K.obj L.obj) :=
  S.compm (S.tensHom (S.eps K.obj) (S.idm L.obj)) (S.compm (S.gamma K.obj S.unit L.obj) (S.compm (S.tensHom (S.idm K.obj) (S.tensHom r (S.idm L.obj))) (S.tensHom (S.idm K.obj) (S.eta L.obj))))
def EqFam (S : SkM) {X Y : S.Ob} (f g : S.Hom S.unit S.unit → S.Hom X Y) (E : S.Ob) (e : S.Hom E X) : Prop :=
  (∀ r : S.Hom S.unit S.unit, S.compm (f r) e = S.compm (g r) e) ∧
  ∀ {W : S.Ob} (w : S.Hom W X), (∀ r : S.Hom S.unit S.unit, S.compm (f r) w = S.compm (g r) w) → ∃! u : S.Hom W E, S.compm e u = w
def IsEq (S : SkM) {X Y : S.Ob} (f g : S.Hom X Y) (E : S.Ob) (e : S.Hom E X) : Prop :=
  S.compm f e = S.compm g e ∧ ∀ {W : S.Ob} (w : S.Hom W X), S.compm f w = S.compm g w → ∃! u : S.Hom W E, S.compm e u = w
def HasLimitsS (S : SkM) : Prop :=
  ∀ {X Y : S.Ob} (f g : S.Hom X Y), ∃ (E : S.Ob) (e : S.Hom E X), IsEq S f g E e
def PreservesFiniteLimitsRight (S : SkM) : Prop :=
  ∀ (M : S.Ob) {X Y : S.Ob} (f g : S.Hom X Y) (E : S.Ob) (e : S.Hom E X), IsEq S f g E e → IsEq S (S.tensHom f (S.idm M)) (S.tensHom g (S.idm M)) (S.tens E M) (S.tensHom e (S.idm M))
def IsRightMonE (S : SkM) (tensE : EObj S → EObj S → EObj S) (tensEH : ∀ {A B C D : EObj S}, EHom S A C → EHom S B D → EHom S (tensE A B) (tensE C D)) (gammaZ : ∀ A B C : EObj S, EHom S (tensE A (tensE B C)) (tensE (tensE A B) C)) (etaZ : ∀ A : EObj S, EHom S A (tensE (unitE S) A)) (epsZ : ∀ A : EObj S, EHom S (tensE A (unitE S)) A) : Prop :=
  (∀ K L M N : EObj S, compE S (compE S (tensEH (gammaZ K L M) (idE S N)) (gammaZ K (tensE L M) N)) (tensEH (idE S K) (gammaZ L M N)) = compE S (gammaZ (tensE K L) M N) (gammaZ K L (tensE M N))) ∧
  (∀ M N : EObj S, compE S (gammaZ (unitE S) M N) (etaZ (tensE M N)) = tensEH (etaZ M) (idE S N)) ∧
  (∀ M N : EObj S, compE S (epsZ (tensE M N)) (gammaZ M N (unitE S)) = tensEH (idE S M) (epsZ N)) ∧
  (∀ M N : EObj S, compE S (compE S (tensEH (epsZ M) (idE S N)) (gammaZ M (unitE S) N)) (tensEH (idE S M) (etaZ N)) = idE S (tensE M N)) ∧
  (compE S (epsZ (unitE S)) (etaZ (unitE S)) = idE S (unitE S))
structure ZStruct (S : SkM) where
  tensE : EObj S → EObj S → EObj S
  tensEH : ∀ {A B C D : EObj S}, EHom S A C → EHom S B D → EHom S (tensE A B) (tensE C D)
  gammaZ : ∀ A B C : EObj S, EHom S (tensE A (tensE B C)) (tensE (tensE A B) C)
  etaZ : ∀ A : EObj S, EHom S A (tensE (unitE S) A)
  epsZ : ∀ A : EObj S, EHom S (tensE A (unitE S)) A
  zmap : ∀ A B : EObj S, S.Hom (tensE A B).obj (S.tens A.obj B.obj)
  z_eq : ∀ A B : EObj S, EqFam S (fun r => S.tensHom (A.lam r) (S.idm B.obj)) (fun r => rhoOf S A B r) (tensE A B).obj (zmap A B)
  lam_inh : ∀ (A B : EObj S) (r : S.Hom S.unit S.unit), S.compm (zmap A B) ((tensE A B).lam r) = S.compm (S.tensHom (S.idm A.obj) (B.lam r)) (zmap A B)
  tensEH_z : ∀ {A B C D : EObj S} (f : EHom S A C) (g : EHom S B D), S.compm (zmap C D) (tensEH f g).1 = S.compm (S.tensHom f.1 g.1) (zmap A B)
  mon : IsRightMonE S tensE tensEH gammaZ etaZ epsZ
  diag_gamma : ∀ A B C : EObj S, S.compm (S.tensHom (zmap A B) (S.idm C.obj)) (S.compm (zmap (tensE A B) C) (gammaZ A B C).1) = S.compm (S.gamma A.obj B.obj C.obj) (S.compm (S.tensHom (S.idm A.obj) (zmap B C)) (zmap A (tensE B C)))
  diag_eta : ∀ A : EObj S, S.compm (zmap (unitE S) A) (etaZ A).1 = S.eta A.obj
  diag_eps : ∀ A : EObj S, S.compm (S.eps A.obj) (zmap A (unitE S)) = (epsZ A).1
def claim_1 : Prop :=
  ∀ S : SkM, IsRightMon S → HasLimitsS S → PreservesFiniteLimitsRight S → ∃! Z : ZStruct S, True

end Audit.A3451s6
