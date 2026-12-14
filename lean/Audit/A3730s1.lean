import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3730s1

structure MDP where
  State : Type
  Action : Type
  transition : State → Action → State → ℝ
  reward : State → Action → ℝ
  gamma : ℝ
  behavior : State → Action → ℝ
  Rmax : ℝ

def ActionExpectation (S A : Type) : Type :=
  (S → A → ℝ) → (S → A → ℝ) → S → ℝ

structure CQLIterates (S A : Type) where
  mu : ℕ → S → A → ℝ
  hatQ : ℕ → S → A → ℝ
  Q : ℕ → S → A → ℝ

def claim_1 : Prop :=
  ∀ (M : MDP) (expectation : ActionExpectation M.State M.Action)
      (iterates : CQLIterates M.State M.Action),
    0 < M.gamma ∧ M.gamma < 1 →
    (∀ s a, |M.reward s a| ≤ M.Rmax) →
    (∀ s a, 0 < M.behavior s a) →
    ∀ k : ℕ, ∃ alpha_k : ℝ,
      0 < alpha_k ∧
      ∀ s : M.State,
        expectation M.behavior (iterates.hatQ k) s -
            expectation (iterates.mu k) (iterates.hatQ k) s >
          expectation M.behavior (iterates.Q k) s -
            expectation (iterates.mu k) (iterates.Q k) s

end Audit.A3730s1
