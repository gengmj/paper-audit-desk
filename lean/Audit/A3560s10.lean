import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s10

structure Graph (V : Type*) [Fintype V] where
  adj : V → V → ℕ
  symm : ∀ u v, adj u v = adj v u
  no_loop : ∀ v, adj v v = 0

def laplacian (V : Type*) [Fintype V] (G : Graph V) (f : V → ℤ) : V → ℤ :=
  fun v => ∑ w : V, (G.adj v w : ℤ) * (f v - f w)

def linearEquivalent (V : Type*) [Fintype V] (G : Graph V) (D₁ D₂ : V → ℤ) : Prop :=
  ∃ f : V → ℤ, D₁ - D₂ = laplacian V G f

def outdeg (V : Type*) [Fintype V] [DecidableEq V] (G : Graph V) (A : Finset V) (v : V) : ℕ :=
  ∑ w ∈ Finset.univ \ A, G.adj v w

def isQReduced (V : Type*) [Fintype V] [DecidableEq V] (G : Graph V) (q : V) (D : V → ℤ) : Prop :=
  (∀ v : V, v ≠ q → 0 ≤ D v) ∧
  ∀ A : Finset V, A.Nonempty → (∀ v ∈ A, v ≠ q) →
    ∃ v ∈ A, D v < (outdeg V G A v : ℤ)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : Graph V) (q : V),
  ∀ (D : V → ℤ),
  ∃! D' : V → ℤ, isQReduced V G q D' ∧ linearEquivalent V G D' D

end Audit.A3560s10
