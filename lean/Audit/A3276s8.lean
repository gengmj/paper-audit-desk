import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s8

noncomputable def vertexDeg {V : Type} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card {w // G.Adj v w}

noncomputable def minDeg {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | ∃ v : V, vertexDeg G v = d}

noncomputable def isolationNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, Finset.card D = k ∧ ∀ u v : V, (∀ w ∈ D, w ≠ u ∧ ¬ G.Adj w u) → (∀ w ∈ D, w ≠ v ∧ ¬ G.Adj w v) → u = v ∨ ¬ G.Adj u v}

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V), minDeg G ≤ 1 → isolationNumber Gᶜ = 1

end Audit.A3276s8
