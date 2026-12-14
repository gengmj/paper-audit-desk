import Mathlib
import Audit.A3643
import Audit.A3643s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3643s1

theorem solution : Audit.A3643.claim_1 ↔ Audit.A3643s1.claim_1 := by
  have hmean : ∀ (n : ℕ) (y : Fin n → ℝ) (k : ℕ),
      Audit.A3643s1.elementarySymmetricMean y k = Audit.A3643.esymmMean n y k := by
    intro n y k
    unfold Audit.A3643s1.elementarySymmetricMean Audit.A3643.esymmMean
    have hset : Finset.powersetCard k (Finset.univ : Finset (Fin n)) =
        Finset.univ.filter (fun t : Finset (Fin n) => t.card = k) := by
      ext t
      simp [Finset.mem_powersetCard]
    rw [hset]
  have hscale : ∀ (n : ℕ) (y : Fin n → ℝ) (lam : ℝ) (k : ℕ),
      Audit.A3643s1.elementarySymmetricMean (fun i => lam * y i) k =
        lam ^ k * Audit.A3643s1.elementarySymmetricMean y k := by
    intro n y lam k
    unfold Audit.A3643s1.elementarySymmetricMean
    have hprod : ∀ t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (∏ i ∈ t, lam * y i) = lam ^ k * ∏ i ∈ t, y i := by
      intro t ht
      have htcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
      rw [Finset.prod_mul_distrib, Finset.prod_const, htcard]
    rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum]
    ring
  constructor
  · intro hA n s hs lam
    obtain ⟨y, hy⟩ := hs
    refine ⟨fun i => lam * y i, ?_⟩
    intro k hk
    show lam ^ k * s k = Audit.A3643s1.elementarySymmetricMean (fun i => lam * y i) k
    rw [hy k hk, hscale n y lam k]
  · intro hB n lam s hs
    obtain ⟨y, hy⟩ := hs
    have hsNat : Audit.A3643s1.AttainableTuple n
        (fun k => if hk : k < n + 1 then s ⟨k, hk⟩ else 0) := by
      refine ⟨y, ?_⟩
      intro k hk
      have hk2 : k < n + 1 := by omega
      show (if hkk : k < n + 1 then s ⟨k, hkk⟩ else 0) =
        Audit.A3643s1.elementarySymmetricMean y k
      rw [dif_pos hk2, hmean n y k]
      exact hy ⟨k, hk2⟩
    obtain ⟨y', hy'⟩ := hB n _ hsNat lam
    refine ⟨y', ?_⟩
    intro j
    show lam ^ (j : ℕ) * s j = Audit.A3643.esymmMean n y' (j : ℕ)
    rw [← hmean n y' (j : ℕ)]
    have hj : (j : ℕ) < n + 1 := j.2
    have h1 := hy' (j : ℕ) (by omega)
    dsimp only at h1
    rw [dif_pos hj] at h1
    simpa using h1

end Sub.S3643s1
