import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3677

/-- 记 s_k(y) 为初等对称均值：对 k 元子集 t 的乘积求平均，k 大于 n 时为空和。 -/
noncomputable def esymmMean (n : ℕ) (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ)⁻¹ *
    ((Finset.univ.filter (fun t : Finset (Fin n) => t.card = k)).sum fun t => (∏ i ∈ t, y i))

/-- 论文中的 attainable tuple：由某个实向量 y 的归一化初等对称均值给出。 -/
def attainable (n : ℕ) (s : Fin (n + 1) → ℝ) : Prop :=
  ∃ y : Fin n → ℝ, ∀ k : Fin (n + 1), s k = esymmMean n y k.val

theorem esymmMean_smul (n k : ℕ) (y : Fin n → ℝ) (lam : ℝ) :
    esymmMean n (fun i => lam * y i) k = lam ^ k * esymmMean n y k := by
  unfold esymmMean
  calc
    (Nat.choose n k : ℝ)⁻¹ *
        ((Finset.univ.filter (fun t : Finset (Fin n) => t.card = k)).sum
          fun t => (∏ i ∈ t, lam * y i))
        = (Nat.choose n k : ℝ)⁻¹ *
        ((Finset.univ.filter (fun t : Finset (Fin n) => t.card = k)).sum
          fun t => lam ^ k * ∏ i ∈ t, y i) := by
            congr 1
            apply Finset.sum_congr rfl
            intro t ht
            simp only [Finset.mem_filter] at ht
            rw [Finset.prod_mul_distrib]
            simp [ht.2]
    _ = (Nat.choose n k : ℝ)⁻¹ *
        (lam ^ k *
        ((Finset.univ.filter (fun t : Finset (Fin n) => t.card = k)).sum
          fun t => ∏ i ∈ t, y i)) := by
            simp_rw [Finset.mul_sum]
    _ = lam ^ k *
        ((Nat.choose n k : ℝ)⁻¹ *
        ((Finset.univ.filter (fun t : Finset (Fin n) => t.card = k)).sum
          fun t => ∏ i ∈ t, y i)) := by
            ring


/-- Lemma 2.1 (i)：可及元组在缩放下封闭。 -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (s : Fin (n + 1) → ℝ), attainable n s →
    ∀ lam : ℝ, attainable n (fun k => lam ^ k.val * s k)

theorem prove_claim_1 : claim_1 := by
  intro n s hs lam
  rcases hs with ⟨y, hy⟩
  refine ⟨fun i => lam * y i, ?_⟩
  intro k
  change lam ^ k.val * s k = esymmMean n (fun i => lam * y i) k.val
  rw [hy k]
  exact (esymmMean_smul n k.val y lam).symm

end Audit.A3677
