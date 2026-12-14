import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s3

def IsMultipartiteGraph (r m : ℕ) (F : SimpleGraph (Fin m)) : Prop :=
  ∃ c : Fin m → Fin r, ∀ u v : Fin m, F.Adj u v → c u ≠ c v

def IsTuranGraph (r n : ℕ) (T : SimpleGraph (Fin n)) : Prop :=
  ∃ part : Fin n → Fin r,
    (∀ a b : Fin r,
      (Finset.univ.filter (fun u => part u = a)).card ≤
        (Finset.univ.filter (fun u => part u = b)).card + 1) ∧
    ∀ u v : Fin n, T.Adj u v ↔ u ≠ v ∧ part u ≠ part v

def ContainsGraph {m n : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin m → Fin n, Function.Injective f ∧
    ∀ u v : Fin m, F.Adj u v → G.Adj (f u) (f v)

noncomputable def EdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card G.edgeSet

noncomputable def EdgeDiff {n : ℕ} (G T : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {x : Sym2 (Fin n) // (x ∈ G.edgeSet ∧ x ∉ T.edgeSet) ∨ (x ∈ T.edgeSet ∧ x ∉ G.edgeSet)}

def claim_1 : Prop :=
  ∀ (r m : ℕ), 2 ≤ r →
    ∀ F : SimpleGraph (Fin m), IsMultipartiteGraph (r + 1) m F →
      ∀ δ : ℝ, 0 < δ →
        ∃ ε : ℝ, 0 < ε ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
            (1 - 1 / (r : ℝ) - ε) * (n : ℝ) ^ 2 / 2 < (EdgeCount G : ℝ) →
              ContainsGraph F G ∨
                ∃ T : SimpleGraph (Fin n), IsTuranGraph r n T ∧
                  ((EdgeDiff G T : ℕ) : ℝ) < δ * (n : ℝ) ^ 2

end Audit.A2765s3
