import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s84

def HasDegreeWord (p k : ℕ) [Fact p.Prime] (u : {x : ZMod p // x ≠ 0} → ZMod p) : Prop :=
  ∃! P : Polynomial (ZMod p),
    P.natDegree ≤ p - 1 - 1 ∧ P.natDegree = k ∧
      ∀ x : {x : ZMod p // x ≠ 0}, Polynomial.eval x.val P = u x

def IsDeepHoleWord (p k : ℕ) [Fact p.Prime] (u : {x : ZMod p // x ≠ 0} → ZMod p) : Prop :=
  (∃ Q : Polynomial (ZMod p), Q.natDegree ≤ k - 1 ∧
    (Finset.univ.filter (fun x => u x ≠ Polynomial.eval x.val Q)).card = p - 1 - k) ∧
  ∀ Q : Polynomial (ZMod p), Q.natDegree ≤ k - 1 →
    p - 1 - k ≤ (Finset.univ.filter (fun x => u x ≠ Polynomial.eval x.val Q)).card

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B ≤ p → k ≤ p - 1 →
    ∀ u : {x : ZMod p // x ≠ 0} → ZMod p,
      HasDegreeWord p k u ↔ IsDeepHoleWord p k u

end Audit.A3348s84
