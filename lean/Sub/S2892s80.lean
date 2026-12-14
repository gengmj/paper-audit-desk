import Mathlib
import Audit.A2892
import Audit.A2892s80

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s80

theorem solution : Audit.A2892.claim_80 ↔ Audit.A2892s80.claim_1 := by
  have key : ∀ l : ℤ, IsCoprime l 2 → (2 : ℤ) ∣ l → False := by
    intro l hl hd
    obtain ⟨u, v, huv⟩ := hl
    obtain ⟨k, hk⟩ := hd
    have h2 : (2 : ℤ) ∣ 1 := by
      refine ⟨u * k + v, ?_⟩
      rw [← huv, hk]
      ring
    norm_num at h2
  have h80 : ¬ Audit.A2892.claim_80 := by
    intro H
    have hQ : Audit.A2892.mxQhyp 4 2 := by
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      exact ⟨1, 0, by norm_num⟩
    have hG : Audit.A2892.mxGamma (4 / 2) ⟨1, 0, 0, 1⟩ := by
      refine ⟨?_, by norm_num⟩
      norm_num [Audit.A2892.mxSL]
    have hspec := H 4 2 hQ ⟨1, 0, 0, 1⟩ hG
    have hL : (2 : ℤ) ∣ (1 : ℤ) * (0 / (4 / 2)) - 0 * 1 := by norm_num
    obtain ⟨l, hl, -, hd⟩ := hspec.mp hL
    have hd2 : (2 : ℤ) ∣ l := by
      have hdn := dvd_neg.mpr hd
      simpa using hdn
    exact key l hl hd2
  have h1 : ¬ Audit.A2892s80.claim_1 := by
    intro H
    have hspec := H 2 1 2 1 0 0 1 (by norm_num) (by norm_num) (by norm_num)
    have hL : (1 : ℤ) * 0 ≡ 0 * 1 [ZMOD 2] := by norm_num [Int.ModEq]
    obtain ⟨ell, hell, -, hb⟩ := hspec.mp hL
    have hd : (2 : ℤ) ∣ ell := by
      have hdvd := Int.modEq_iff_dvd.mp hb
      simpa using hdvd
    exact key ell hell hd
  exact ⟨fun h => absurd h h80, fun h => absurd h h1⟩

end Sub.S2892s80
