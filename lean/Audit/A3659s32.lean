import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3659s32

noncomputable def l1On {m : Nat} (T : Finset (Fin m)) (x : Fin m → Real) : Real :=
  ∑ i ∈ T, |x i|
noncomputable def l2On {m : Nat} (T : Finset (Fin m)) (x : Fin m → Real) : Real :=
  Real.sqrt (∑ i ∈ T, (x i) ^ 2)
noncomputable def claim_1 : Prop :=
  ∀ (m M J : Nat) (h x0 : Fin m → Real) (T0 T1 T01 : Finset (Fin m))
    (T : Nat → Finset (Fin m)) (rho eta : Real),
    (∀ j : Nat, 1 ≤ j → (T j).card = M) →
    (∀ j : Nat, 1 ≤ j → Disjoint T0 (T j)) →
    Disjoint T0 T1 →
    T01 = T0 ∪ T1 →
    rho = (T0.card : Real) / (M : Real) →
    eta = l1On (Finset.univ \ T0) x0 / Real.sqrt (T0.card : Real) →
    (∑ j ∈ Finset.Ico 2 (J + 1), l2On (T j) h) ≤
      l1On (Finset.univ \ T01) h / Real.sqrt (M : Real) ∧
    l1On (Finset.univ \ T01) h / Real.sqrt (M : Real) ≤
      Real.sqrt rho * (l2On T0 h + 2 * eta)

end Audit.A3659s32
