import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2888s4

structure ActionProfile (n : ℕ) where
  report : Fin n → ℝ
  diffusion : Fin n → Finset (Fin n)

structure AuctionModel (n : ℕ) where
  n_pos : 0 < n
  seller : Fin n
  neighbors : Fin n → Finset (Fin n)
  valuation : Fin n → ℝ
  buyers : Finset (Fin n)
  buyers_eq : buyers = Finset.univ.erase seller
  neighbors_nonempty : ∀ i, neighbors i ≠ ∅
  neighbors_no_self : ∀ i, i ∉ neighbors i
  valuations_nonnegative : ∀ i, 0 ≤ valuation i
  seller_valuation_zero : valuation seller = 0
  feasible : Set (ActionProfile n)
  idmPayment : Fin n → ActionProfile n → ℝ

def SameExceptReport (n : ℕ) (i : Fin n)
    (a' a'' : ActionProfile n) : Prop :=
  a'.diffusion = a''.diffusion ∧
    ∀ j, j ≠ i → a'.report j = a''.report j

def claim_1 : Prop :=
  ∀ (n : ℕ) (M : AuctionModel n),
    ∀ (a' : ActionProfile n) (i : Fin n),
      a' ∈ M.feasible →
      i ∈ M.buyers →
      ∀ (a'' : ActionProfile n),
        a'' ∈ M.feasible →
        SameExceptReport n i a' a'' →
        M.idmPayment i a' = M.idmPayment i a''

end Audit.A2888s4
