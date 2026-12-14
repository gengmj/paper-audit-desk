import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s3

def claim_1 : Prop := by
  classical
  exact ∀ (eps0 eps1 : ℝ), 0 < eps0 → eps0 < 1 → 0 < eps1 →
    ∃ f : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop f (fun n : ℕ => (n : ℝ)) ∧
    ∀ (n : ℕ) (F : Type) [Field F] [Fintype F],
      (n : ℝ) ^ ((n : ℝ) / 2) < (Fintype.card F : ℝ) →
      ∀ (dpm : ℝ) (cnt : Submodule F (Fin n → F) → ℕ)
        (Grdm : Finset (Submodule F (Fin n → F)))
        (PA PX PY : Submodule F (Fin n → F) → ℝ),
        (∀ V ∈ Grdm, (2 : ℝ) ^ (dpm - 1 / (n : ℝ)) < (cnt V : ℝ) ∧
          (cnt V : ℝ) ≤ (2 : ℝ) ^ dpm) →
        (∀ V, 0 ≤ PA V) → (∀ V, 0 ≤ PX V) → (∀ V, 0 ≤ PY V) →
        ∑ V ∈ Grdm.filter (fun V => PX V < eps1 * PY V), PA V ≤
          (2 : ℝ) ^ (f n) * (2 : ℝ) ^ n * eps1 ^ (eps0 * (n : ℝ) / 100)

end Audit.A3562s3
