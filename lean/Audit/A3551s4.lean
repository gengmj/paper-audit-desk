import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s4

def GenericMat (q r p : ℕ) (M : Matrix (Fin q) (Fin r) (ZMod p)) : Prop :=
  ∀ (k : ℕ) (I : Fin k → Fin q), Function.Injective I →
    ∀ (J : Fin k → Fin r), Function.Injective J →
    (Matrix.submatrix M I J).det ≠ 0

def applyMat (p q r : ℕ) (F : Type) [Field F] [Algebra (ZMod p) F]
    (M : Matrix (Fin q) (Fin r) (ZMod p)) (y : Fin r → F) : Fin q → F :=
  fun i => ∑ j : Fin r, algebraMap (ZMod p) F (M i j) * y j

def InT (p n r : ℕ) (F : Type) [Field F] [Algebra (ZMod p) F]
    (fj : Fin n → F) (e : Finset (Fin n)) : Prop :=
  Module.finrank (ZMod p) (Submodule.span (ZMod p) (fj '' ↑e)) = r

def claim_1 : Prop :=
  ∀ (q r p a n z : ℕ) [Fact (Nat.Prime p)] (F : Type) [Field F] [Algebra (ZMod p) F],
    2 ^ (8 * q) < p → p < 2 ^ (9 * q) → 1 ≤ r → r ≤ q → 1 ≤ a →
    Nat.card F = p ^ a →
    ∀ (M : Matrix (Fin q) (Fin r) (ZMod p)), GenericMat q r p M →
    ∀ (f : Fin z → Fin n → F), (∀ j : Fin z, Function.Injective (f j)) →
    ∀ (φ : Fin q → Fin n), Function.Injective φ →
    ∀ (e : Finset (Fin n)), e.card = r →
    e ⊆ Finset.univ.image φ →
    ∀ (y : Fin r → F) (j : Fin z),
    InT p n r F (f j) e →
    (∀ i : Fin q, φ i ∈ e → f j (φ i) = applyMat p q r F M y i) →
    (∀ e' : Finset (Fin n), e'.card = r → e' ⊆ Finset.univ.image φ →
      InT p n r F (f j) e') ∧
    Function.Injective (applyMat p q r F M y)

end Audit.A3551s4
