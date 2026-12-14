import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s27

noncomputable def degVal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u => G.Adj v u)).card

noncomputable def indNumber {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset V => ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ G.Adj u v)).card

noncomputable def pairTerm {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u v : V) : ℝ :=
  ((2 : ℝ) ^ (degVal G u) + (2 : ℝ) ^ (degVal G v) - 1) ^ ((1 : ℝ) / (((degVal G u * degVal G v : ℕ) : ℝ)))

noncomputable def edgeTerm {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨pairTerm G, fun a b => by
    unfold pairTerm
    rw [add_comm ((2 : ℝ) ^ (degVal G a)) ((2 : ℝ) ^ (degVal G b)), mul_comm (degVal G a) (degVal G b)]⟩

noncomputable def edgeProd {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ := by
  classical
  exact ∏ e ∈ G.edgeFinset, edgeTerm G e

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ v : V, degVal G v ≠ 0) →
    (∀ v : V, degVal G v ≤ 5) →
    (indNumber G : ℝ) ≤ edgeProd G

end Audit.A3613s27
