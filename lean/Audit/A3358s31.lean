import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s31

def innerVec {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i
def corrFun {n m : ℕ} (x : Fin m → Fin n → ℝ) (y mu u : Fin n → ℝ) (γ : ℝ) (j : Fin m) : ℝ := innerVec (x j) (y - (mu + γ • u))
def claim_1 : Prop :=
∀ (n m : ℕ) (y : Fin n → ℝ) (x : Fin m → Fin n → ℝ) (A : Finset (Fin m)) (muA uA : Fin n → ℝ) (Chat AA : ℝ) (chat a : Fin m → ℝ),
(∑ i, y i = 0) →
(∀ j, ∑ i, x j i = 0) →
(∀ j, ∑ i, (x j i) ^ 2 = 1) →
LinearIndependent ℝ x →
(∀ j, chat j = innerVec (x j) (y - muA)) →
(∀ j, a j = innerVec (x j) uA) →
(∀ j, |(chat j)| ≤ Chat) →
(∃ j, |(chat j)| = Chat) →
(∀ γ j, j ∈ A → |(corrFun x y muA uA γ j)| = Chat - γ * AA) →
(∀ γ j, corrFun x y muA uA γ j = chat j - γ * a j) →
(∃ γ, (∃ j, j ∉ A ∧ 0 < γ ∧ (γ = (Chat - chat j) / (AA - a j) ∨ γ = (Chat + chat j) / (AA + a j))) ∧ ∀ δ, (∃ j, j ∉ A ∧ 0 < δ ∧ (δ = (Chat - chat j) / (AA - a j) ∨ δ = (Chat + chat j) / (AA + a j))) → γ ≤ δ) →
(∀ j, j ∉ A → AA - a j ≠ 0 → corrFun x y muA uA ((Chat - chat j) / (AA - a j)) j = Chat - ((Chat - chat j) / (AA - a j)) * AA) →
(∀ j, j ∉ A → AA + a j ≠ 0 → - corrFun x y muA uA ((Chat + chat j) / (AA + a j)) j = Chat - ((Chat + chat j) / (AA + a j)) * AA) →
∃ γhat : ℝ, ∃ jhat : Fin m, ∃ Aplus : Finset (Fin m), ∃ Cplus : ℝ,
0 < γhat ∧
(∀ δ, (∃ j, j ∉ A ∧ 0 < δ ∧ (δ = (Chat - chat j) / (AA - a j) ∨ δ = (Chat + chat j) / (AA + a j))) → γhat ≤ δ) ∧
(γhat = (Chat - chat jhat) / (AA - a jhat) ∨ γhat = (Chat + chat jhat) / (AA + a jhat)) ∧
jhat ∉ A ∧ |(corrFun x y muA uA γhat jhat)| = Chat - γhat * AA ∧
Aplus = insert jhat A ∧ Cplus = Chat - γhat * AA

end Audit.A3358s31
