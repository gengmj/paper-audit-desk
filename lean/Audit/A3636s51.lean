import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s51

universe u

def claim_1 : Prop :=
  ∀ {R : Type u} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin m) (Fin m) R)
    (q : ℕ)
    (k : Fin q → ℕ × ℕ),
    ∀ p r : Fin q,
      Matrix.kronecker (A ^ (k p).1) (B ^ (k p).2) *
        Matrix.kronecker (A ^ (k r).1) (B ^ (k r).2) =
      Matrix.kronecker (A ^ (k r).1) (B ^ (k r).2) *
        Matrix.kronecker (A ^ (k p).1) (B ^ (k p).2)

end Audit.A3636s51
