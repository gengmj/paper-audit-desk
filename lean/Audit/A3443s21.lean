import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s21

def codeVec {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] (tr : K → L) (θ : K) (n : ℕ) (β : K) : Fin n → L :=
  fun i => tr (β * θ ^ (i : ℕ))
def codeWeight {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] (tr : K → L) (θ : K) (n : ℕ) (β : K) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => codeVec tr θ n β i ≠ 0)).card
def enumCount {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] (tr : K → L) (θ : K) (n : ℕ) (w : ℕ) : ℕ :=
  (Finset.univ.filter (fun β : K => codeWeight tr θ n β = w)).card
def codeImageCard {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] (tr : K → L) (θ : K) (n : ℕ) : ℕ :=
  (Finset.univ.image (codeVec tr θ n)).card
def claim_1 : Prop :=
  ∀ p s m q r N n : ℕ,
    p.Prime → 0 < s → 0 < m → q = p ^ s → r = q ^ m →
    1 < N → N ∣ r - 1 → (q - 1) ∣ r - 1 → n = (r - 1) / N →
    Nat.gcd ((r - 1) / (q - 1)) N = 4 →
    ∀ (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L],
      Fintype.card K = r → Fintype.card L = q →
      ∀ (tr : K → L) (α θ : K), θ = α ^ N →
        (∀ x : K, x ≠ 0 → ∃ k : ℕ, α ^ k = x) →
        (p % 4 = 1 →
          ∀ u1 v1 : ℤ,
            (q : ℝ) ^ ((m : ℝ) / 2) = (u1 : ℝ) ^ 2 + 4 * (v1 : ℝ) ^ 2 →
            u1 % 4 = 1 → Int.gcd u1 p = 1 →
            codeImageCard tr θ n = q ^ m ∧
            (∀ w : ℕ, (enumCount tr θ n w : ℝ) =
              if w = 0 then 1
              else if (w : ℝ) = ((q : ℝ) - 1) * ((r : ℝ) + Real.sqrt (r : ℝ) + 2 * (u1 : ℝ) * (r : ℝ) ^ ((1 : ℝ) / 4)) / ((N : ℝ) * (q : ℝ)) then ((r : ℝ) - 1) / 4
              else if (w : ℝ) = ((q : ℝ) - 1) * ((r : ℝ) + Real.sqrt (r : ℝ) - 2 * (u1 : ℝ) * (r : ℝ) ^ ((1 : ℝ) / 4)) / ((N : ℝ) * (q : ℝ)) then ((r : ℝ) - 1) / 4
              else if (w : ℝ) = ((q : ℝ) - 1) * ((r : ℝ) - Real.sqrt (r : ℝ) + 4 * (v1 : ℝ) * (r : ℝ) ^ ((1 : ℝ) / 4)) / ((N : ℝ) * (q : ℝ)) then ((r : ℝ) - 1) / 4
              else if (w : ℝ) = ((q : ℝ) - 1) * ((r : ℝ) - Real.sqrt (r : ℝ) - 4 * (v1 : ℝ) * (r : ℝ) ^ ((1 : ℝ) / 4)) / ((N : ℝ) * (q : ℝ)) then ((r : ℝ) - 1) / 4
              else 0)) ∧
        (p % 4 = 3 →
          codeImageCard tr θ n = q ^ m ∧
          (∀ w : ℕ, (enumCount tr θ n w : ℝ) =
            if w = 0 then 1
            else if (w : ℝ) = ((q : ℝ) - 1) * ((r : ℝ) - Real.sqrt (r : ℝ)) / ((N : ℝ) * (q : ℝ)) then 3 * ((r : ℝ) - 1) / 4
            else if (w : ℝ) = ((q : ℝ) - 1) * ((r : ℝ) + 3 * Real.sqrt (r : ℝ)) / ((N : ℝ) * (q : ℝ)) then ((r : ℝ) - 1) / 4
            else 0))

end Audit.A3443s21
