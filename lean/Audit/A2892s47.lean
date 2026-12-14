import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s47

/-
Item 1: The paper states the explicit formula and Fourier expansion of f_{23AB}.

The paper writes (as printed):
f_{23AB} = (23/12)*E_2^{(23)} - 69*η^2*η(23)^2 + 92*η(2)^2*η(46)^2
           + 92*η*η(2)*η(23)*η(46) + 23*η^3*η(23)^3/(η(2)*η(46))
         = 23/12 + 23q^3 + 23q^4 + 23q^6 + 46q^8 + 23q^9 + ...

Context from the paper:
- E_2^{(n)}(τ) := (1/(n-1))(E_2(nτ) - E_2(τ)) = 1 + (24/(n-1)) Σ_{k≥1} σ_1(k)(q^k - q^{nk})
- η(n) := η(nτ), η := η(τ) (Dedekind eta)
- e(x) := exp(2πi x)
- f_g is a holomorphic weight-2 modular form for Γ_0(|g|h_g) (here |g|=23, h_g=1, so Γ_0(23))
- The sum q^{-1/8} Σ H_n(g) q^n relates to f_g via equation (eq:fg)
-/

def claim_1 : Prop :=
  ∀ (f : PowerSeries ℚ),
  ∀ (E2_23 eta eta2 eta23 eta46 : PowerSeries ℚ),
    -- f = (23/12)*E_2^{(23)} - 69*η²*η(23)² + 92*η(2)²*η(46)² + 92*η*η(2)*η(23)*η(46) + 23*η³*η(23)³/(η(2)*η(46))
    f = (23/12) • E2_23 - 69 • (eta * eta * eta23 * eta23)
        + 92 • (eta2 * eta2 * eta46 * eta46)
        + 92 • (eta * eta2 * eta23 * eta46)
        + 23 • ((eta * eta * eta * eta23 * eta23 * eta23) * (eta2 * eta46)⁻¹) →
    -- Then the Fourier coefficients are as printed: 23/12 + 23q^3 + 23q^4 + 23q^6 + 46q^8 + 23q^9 + ...
    (f.coeff 0 = 23/12 ∧
     f.coeff 1 = 0 ∧
     f.coeff 2 = 0 ∧
     f.coeff 3 = 23 ∧
     f.coeff 4 = 23 ∧
     f.coeff 5 = 0 ∧
     f.coeff 6 = 23 ∧
     f.coeff 7 = 0 ∧
     f.coeff 8 = 46 ∧
     f.coeff 9 = 23)

end Audit.A2892s47
