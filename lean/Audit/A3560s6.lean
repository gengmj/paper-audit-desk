import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s6

def lapOp (V : Type) [Fintype V] (w : V → V → ℕ) (f : V → ℚ) : V → ℚ :=
  fun v => ∑ u, (w v u : ℚ) * (f v - f u)

def degInt (V : Type) [Fintype V] (D : V → ℤ) : ℤ :=
  ∑ v, D v

def bqOf (V : Type) [Fintype V] [DecidableEq V]
    (pairing : (V → ℚ) → (V → ℚ) → ℚ) (q : V) (D : V → ℤ) : ℚ :=
  pairing
    (fun v => 1 - (if v = q then (Fintype.card V : ℚ) else 0))
    (fun v => (D v : ℚ) - (if v = q then ((degInt V D : ℤ) : ℚ) else 0))

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℕ),
    (∀ a b, w a b = w b a) →
    (∀ a, w a a = 0) →
    (∀ a b, Relation.ReflTransGen (fun x y => 0 < w x y) a b) →
    ∀ (j : V → V → V → ℚ) (pairing : (V → ℚ) → (V → ℚ) → ℚ) (q : V) (gq : V → ℚ),
      lapOp V w gq =
        (fun v => 1 - (if v = q then (Fintype.card V : ℚ) else 0)) →
      gq q = 0 →
      (∀ g', lapOp V w g' =
        (fun v => 1 - (if v = q then (Fintype.card V : ℚ) else 0)) →
        g' q = 0 → g' = gq) →
      (∀ p, lapOp V w (j q p) =
        (fun v => (if v = p then (1 : ℚ) else 0) - (if v = q then (1 : ℚ) else 0)) ∧
        j q p q = 0 ∧
        (∀ f, lapOp V w f =
          (fun v => (if v = p then (1 : ℚ) else 0) - (if v = q then (1 : ℚ) else 0)) →
          f q = 0 → f = j q p)) →
      ((∀ v, gq v = ∑ p, j q p v) ∧
       (∀ D : V → ℤ, bqOf V pairing q D = ∑ v, gq v * (D v : ℚ) ∧
          bqOf V pairing q D = ∑ v, ∑ p, j q p v * (D v : ℚ)) ∧
       (∀ D : V → ℤ, (∀ v, v ≠ q → 0 ≤ D v) → 0 ≤ bqOf V pairing q D))

end Audit.A3560s6
