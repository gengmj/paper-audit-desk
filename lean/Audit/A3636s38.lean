import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s38

open Finset
def claim_1 : Prop :=
  ∀ (n m : ℕ) (k : ℝ) (lamK lamNeg lamNegL lamLine lamLineL : Fin n → ℝ)
    (lamNegLine lamNegLineL lamLineU lamLineUL : Fin m → ℝ)
    (Eneg ELneg : ℝ),
    3 ≤ n → k > 0 → k = n - 1 → m = Nat.choose n 2 →
    (Finset.univ.filter (fun i => lamK i = 0)).card = n - 1 →
    (Finset.univ.filter (fun i => lamK i = (n : ℝ) - 1)).card = 1 →
    (Finset.univ.filter (fun i => lamNegLine i = -2 * ((n : ℝ) - 2))).card = 1 →
    (Finset.univ.filter (fun i => lamNegLine i = -((n : ℝ) - 3))).card = n - 1 →
    (Finset.univ.filter (fun i => lamNegLine i = 2)).card = Nat.choose (n - 1) 2 - 1 →
    (Finset.univ.filter (fun i => lamNegLineL i = 4 * n - 8)).card = 1 →
    (Finset.univ.filter (fun i => lamNegLineL i = 3 * n - 7)).card = n - 1 →
    (Finset.univ.filter (fun i => lamNegLineL i = 2 * n - 6)).card = Nat.choose (n - 1) 2 - 1 →
    Eneg = ELneg →
    Eneg = (n - 1) * (2 * n - 5) + 2 * (n - 3) →
    (∀ i, lamLineU i = -lamNegLine i) →
    (Finset.univ.filter (fun i => lamLineU i = 2 * ((n : ℝ) - 2))).card = 1 →
    (Finset.univ.filter (fun i => lamLineU i = (n : ℝ) - 3)).card = n - 1 →
    (Finset.univ.filter (fun i => lamLineU i = -2)).card = Nat.choose (n - 1) 2 - 1 →
    (Finset.univ.filter (fun i => lamLineUL i = 2)).card = 1 →
    (Finset.univ.filter (fun i => lamLineUL i = (n : ℝ) + 1)).card = n - 1 →
    (Finset.univ.filter (fun i => lamLineUL i = 2 * n)).card = Nat.choose (n - 1) 2 - 1 →
    True

end Audit.A3636s38
