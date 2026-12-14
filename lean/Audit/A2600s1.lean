import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2600s1

def pairDist {n : ℕ} (hn : 0 < n) {α : Type*} [DecidableEq α] (x y : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i => (x i, x ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩) ≠ (y i, y ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)).card

def code421 (p : ℕ) (ω : ZMod p) : Set (Fin (3 * p) → ZMod p) :=
  {v | ∃ a : Polynomial (ZMod p), ((Polynomial.X - 1) ^ 4 * (Polynomial.X - Polynomial.C ω) ^ 2 * (Polynomial.X - Polynomial.C (ω ^ 2))) ∣ a ∧ a.natDegree < 3 * p ∧ ∀ i, v i = a.coeff i.val}

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp : Odd p) (ω : ZMod p), orderOf ω = 3 → 4 ≤ p - 1 →
    Nat.card (code421 p ω) = p ^ (3 * p - 9 + 2) ∧
    (∀ x ∈ code421 p ω, ∀ y ∈ code421 p ω, x ≠ y →
      9 ≤ pairDist (Nat.mul_pos (by norm_num : (0 : ℕ) < 3) hp.pos) x y) ∧
    (∃ x ∈ code421 p ω, ∃ y ∈ code421 p ω, x ≠ y ∧
      pairDist (Nat.mul_pos (by norm_num : (0 : ℕ) < 3) hp.pos) x y = 9)

end Audit.A2600s1
