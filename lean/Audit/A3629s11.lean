import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s11

def SymmM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop := Matrix.transpose M = M
def ConnM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop := ∀ i j : Fin k, Relation.ReflTransGen (fun a b : Fin k => a ≠ b ∧ M a b ≠ 0) i j
def LoopyM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop := SymmM M ∧ ConnM M ∧ (∀ i j : Fin k, i ≠ j → M i j ≤ 0) ∧ ∀ i : Fin k, 0 ≤ ∑ j : Fin k, M i j
def StrictLoopyM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop := LoopyM M ∧ ∃ i : Fin k, 0 < ∑ j : Fin k, M i j
def LoopLessM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Prop := LoopyM M ∧ ∀ i : Fin k, ∑ j : Fin k, M i j = 0
noncomputable def claim_1 : Prop := ∀ (n : ℕ) (Q L : Matrix (Fin n) (Fin n) ℝ) (Lp Qp : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) (Qh Qhp : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Rh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (m : ℕ) (Qredp Lredp : Matrix (Fin m) (Fin m) ℝ) (Qhredp : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Qredinv : Matrix (Fin m) (Fin m) ℝ) (Rr : Matrix (Fin m) (Fin m) ℝ) (Rhr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ), SymmM Q → ConnM Q → LoopyM Q → LoopLessM L → (∀ (case3n : ℕ) (P : Matrix (Fin case3n) (Fin case3n) ℝ) (S : Matrix (Fin case3n) (Fin case3n) ℝ), True) → (∀ i j : Fin n, Qp i j = Lp i j ∧ Lp i j = -(1 / 2) * (R i j - (1 / (n : ℝ)) * ∑ k : Fin n, (R i k + R j k) + (1 / ((n : ℝ) ^ 2)) * ∑ k : Fin n, ∑ l : Fin n, R k l)) ∧ (StrictLoopyM Q → (∀ i j : Fin (n + 1), Qhp i j = -(1 / 2) * (Rh i j - (1 / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1), (Rh i k + Rh j k) + (1 / (((n : ℝ) + 1) ^ 2)) * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), Rh k l)) ∧ ∀ i j : Fin n, Q⁻¹ i j = (1 / 2) * (Rh (Fin.castSucc i) (Fin.last n) + Rh (Fin.castSucc j) (Fin.last n) - Rh (Fin.castSucc i) (Fin.castSucc j))) ∧ ((∀ i j : Fin m, Qredp i j = Lredp i j ∧ Lredp i j = -(1 / 2) * (Rr i j - (1 / (m : ℝ)) * ∑ k : Fin m, (Rr i k + Rr j k) + (1 / ((m : ℝ) ^ 2)) * ∑ k : Fin m, ∑ l : Fin m, Rr k l)) ∧ (∀ i j : Fin (m + 1), Qhredp i j = -(1 / 2) * (Rhr i j - (1 / ((m : ℝ) + 1)) * ∑ k : Fin (m + 1), (Rhr i k + Rhr j k) + (1 / (((m : ℝ) + 1) ^ 2)) * ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), Rhr k l)) ∧ ∀ i j : Fin m, Qredinv i j = (1 / 2) * (Rhr (Fin.castSucc i) (Fin.last m) + Rhr (Fin.castSucc j) (Fin.last m) - Rhr (Fin.castSucc i) (Fin.castSucc j)))

end Audit.A3629s11
