import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s50

def has_loc_at_most (F : Type*) [Field F] (n k : ℕ)
    (pts : Fin n → (Fin k → F)) (i : Fin n) (r : ℕ) : Prop :=
  ∃ (R : Finset (Fin n)) (coeffs : Fin n → F),
    R.card ≤ r ∧ i ∉ R ∧
    ∀ m : Fin k, pts i m = ∑ j ∈ R, coeffs j * pts j m

def has_info_loc (F : Type*) [Field F] (n k r : ℕ)
    (pts : Fin n → (Fin k → F)) : Prop :=
  ∃ (B : Finset (Fin n)), B.card = k ∧
    LinearIndependent F (fun (i : ↥B) => pts i) ∧
    ∀ i ∈ B, has_loc_at_most F n k pts i r

def has_dist (F : Type*) [Field F] (n k d : ℕ)
    (pts : Fin n → (Fin k → F)) : Prop :=
  ∀ (x : Fin k → F), x ≠ 0 →
    {i : Fin n | ∑ m : Fin k, pts i m * x m ≠ 0}.ncard ≥ d

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] (n k d r : ℕ)
    (pts : Fin n → (Fin k → F)),
    k ≤ n →
    d ≥ 1 →
    r ≥ 1 →
    has_dist F n k d pts →
    has_info_loc F n k r pts →
    ¬(r ∣ k) →
    ∃ (k' : ℕ) (pts' : Fin (k' + (n - k)) → (Fin k' → F)),
      k' > k ∧
      has_dist F (k' + (n - k)) k' d pts' ∧
      has_info_loc F (k' + (n - k)) k' r pts'

end Audit.A3713s50
