import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s25

def kSets (n k : ℕ) : Finset (Finset ℕ) := (Finset.Icc 1 n).powersetCard k
def PairwiseDisjointSets (S : Finset (Finset ℕ)) : Prop := ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B
def MatchingLE (F : Finset (Finset ℕ)) (s : ℕ) : Prop := ∀ S : Finset (Finset ℕ), S ⊆ F → PairwiseDisjointSets S → S.card ≤ s
def MatchingNumberEq (F : Finset (Finset ℕ)) (s : ℕ) : Prop := MatchingLE F s ∧ ∃ S : Finset (Finset ℕ), S ⊆ F ∧ PairwiseDisjointSets S ∧ S.card = s
def AFamily (i n k s : ℕ) : Finset (Finset ℕ) := (kSets n k).filter (fun A => i ≤ (A ∩ Finset.Icc 1 (i * (s + 1) - 1)).card)
def claim_1 : Prop := ∀ n k s i : ℕ, 0 < n → 0 < k → 0 < s → k * (s + 1) ≤ n → 1 ≤ i → i ≤ k → MatchingNumberEq (AFamily i n k s) s ∧ (AFamily 1 n k s).card = Nat.choose n k - Nat.choose (n - s) k ∧ (AFamily 1 n k s).card = ∑ j ∈ Finset.Icc 1 s, Nat.choose (n - j) (k - 1) ∧ (AFamily k n k s).card = Nat.choose (k * (s + 1) - 1) k

end Audit.A3526s25
