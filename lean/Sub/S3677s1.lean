import Mathlib
import Audit.A3677
import Audit.A3677s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3677s1

theorem solution : Audit.A3677.claim_1 ↔ Audit.A3677s1.claim_1 := by
  have hEq : ∀ (n : ℕ) (y : Fin n → ℝ) (k : ℕ),
      Audit.A3677.esymmMean n y k = Audit.A3677s1.elementarySymmetricMean y k := by
    intro n y k
    have hset : Finset.univ.filter (fun t : Finset (Fin n) => t.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext t
      simp [Finset.mem_powersetCard]
    unfold Audit.A3677.esymmMean Audit.A3677s1.elementarySymmetricMean
    rw [hset]
  have hScale : ∀ (n : ℕ) (y : Fin n → ℝ) (k : ℕ) (lam : ℝ),
      Audit.A3677s1.elementarySymmetricMean (fun i => lam * y i) k =
        lam ^ k * Audit.A3677s1.elementarySymmetricMean y k := by
    intro n y k lam
    unfold Audit.A3677s1.elementarySymmetricMean
    have hsum : (∑ t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ∏ i ∈ t, (lam * y i)) =
        lam ^ k * ∑ t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          ∏ i ∈ t, y i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_powersetCard] at ht
      rw [Finset.prod_mul_distrib, Finset.prod_const, ht.2]
    rw [hsum]
    ring
  unfold Audit.A3677.claim_1 Audit.A3677s1.claim_1
  constructor
  · intro h n s hs lam
    obtain ⟨y, hy⟩ := hs
    use fun i => lam * y i
    intro k hk
    show lam ^ k * s k =
      Audit.A3677s1.elementarySymmetricMean (fun i => lam * y i) k
    rw [hy k hk, hScale]
  · intro h n s hs lam
    obtain ⟨y, hy⟩ := hs
    use fun i => lam * y i
    intro k
    show lam ^ k.val * s k =
      Audit.A3677.esymmMean n (fun i => lam * y i) k.val
    rw [hy k, hEq n y k.val, hEq n (fun i => lam * y i) k.val, hScale]

end Sub.S3677s1
