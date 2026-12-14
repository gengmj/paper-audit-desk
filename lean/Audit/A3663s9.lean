import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s9

structure LinearCode (F : Type) [Field F] where
  n : Nat
  k : Nat
  d : Nat
  points : Fin n → Fin k → F
  encode : (Fin k → F) → (Fin n → F)
  encode_linear : ∀ (x y : Fin k → F) (a : F),
    encode (fun i => a * x i + y i) = fun j => a * encode x j + encode y j
  distance : ∀ (x y : Fin k → F), x ≠ y →
    ∃ S : Finset (Fin n), d ≤ S.card ∧
      ∀ j, j ∈ S → encode x j ≠ encode y j
  locality : (r : Nat) → ∀ i : Fin n,
    ∃ R : Finset (Fin n),
      i ∉ R ∧ R.card ≤ r ∧
      ∃ coeff : Fin n → F,
        ∀ j, j ∈ R →
          ∀ l : Fin k, coeff j * points j l = points i l

def claim_1 : Prop :=
  ∀ (F : Type) [Field F],
    ∀ n k d r : Nat,
      2 < d →
      d < r + 3 →
      r ∣ k →
      n = k + k / r + d - 2 →
      ¬ ∃ C : LinearCode F,
        C.n = n ∧ C.k = k ∧ C.d = d ∧
        ∀ i : Fin C.n, ∃ R : Finset (Fin C.n),
          i ∉ R ∧ R.card ≤ r ∧
          ∃ coeff : Fin C.n → F,
            ∀ j, j ∈ R →
              ∀ l : Fin C.k, coeff j * C.points j l = C.points i l

end Audit.A3663s9
