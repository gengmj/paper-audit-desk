import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3638s1

structure MixedGraph (V : Type*) where
  undir : V → V → Bool
  arc : V → V → Bool
  undir_symm : ∀ u v : V, undir u v = undir v u
  undir_irrefl : ∀ u : V, undir u u = false
  arc_irrefl : ∀ u : V, arc u u = false
  no_digon : ∀ u v : V, arc u v = true → arc v u = false
  disjoint : ∀ u v : V, undir u v = true → arc u v = false ∧ arc v u = false

def converseGraph {V : Type*} (D : MixedGraph V) : MixedGraph V where
  undir := D.undir
  arc := fun u v => D.arc v u
  undir_symm := D.undir_symm
  undir_irrefl := D.undir_irrefl
  arc_irrefl := fun u => D.arc_irrefl u
  no_digon := fun u v h => D.no_digon v u h
  disjoint := fun u v h => ⟨(D.disjoint u v h).2, (D.disjoint u v h).1⟩

def hermitianAdj {V : Type*} (D : MixedGraph V) : Matrix V V ℂ :=
  fun u v =>
    if D.undir u v = true then 1
    else if D.arc u v = true then Complex.I
    else if D.arc v u = true then -Complex.I
    else 0

def Hcospectral {V : Type*} [Fintype V] [DecidableEq V] (D₁ D₂ : MixedGraph V) : Prop :=
  (hermitianAdj D₁).charpoly = (hermitianAdj D₂).charpoly

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : MixedGraph V),
    Hcospectral D (converseGraph D)

end Audit.A3638s1
