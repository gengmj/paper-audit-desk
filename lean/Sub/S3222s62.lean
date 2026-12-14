import Mathlib
import Audit.A3222
import Audit.A3222s62

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3222s62

def A3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = j then 0 else 1

def H3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i e => if i = e then 1 else if i.val = (e.val + 1) % 3 then -1 else 0

def v3 (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt k (by norm_num)⟩

lemma graph3 : Audit.A3222.sgGraph A3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [A3]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A3]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [A3, Audit.A3222.sgEntry, Audit.A3222.sgSign]

lemma pos3 : Audit.A3222.sgPositive A3 := by
  refine ⟨graph3, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [A3]

lemma inc3 : Audit.A3222.sgInc A3 H3 := by
  refine ⟨graph3, ?_, ?_, ?_⟩
  · intro i e
    fin_cases i <;> fin_cases e <;>
      simp [H3, Audit.A3222.sgEntry, Audit.A3222.sgSign]
  · intro e
    fin_cases e <;> simp [Fin.sum_univ_three, H3] <;> norm_num
  · intro i j hij
    refine ⟨?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp_all [Fin.sum_univ_three, H3, A3] <;> norm_num
    · intro e
      fin_cases i <;> fin_cases j <;> fin_cases e <;>
        simp_all [H3, A3] <;> norm_num

lemma line3 : Audit.A3222.sgLine H3 = Audit.A3222.sgUL H3 := by
  ext e f
  fin_cases e <;> fin_cases f <;>
    simp [Audit.A3222.sgLine, Audit.A3222.sgUL, Fin.sum_univ_three, H3] <;>
    norm_num

lemma cycle3 : Audit.A3222.sgCycle A3 3 v3 := by
  refine ⟨by norm_num, by rfl, ?_, ?_⟩
  · intro a ha b hb hab
    have ha3 : a < 3 := ha
    have hb3 : b < 3 := hb
    have hv := congrArg Fin.val hab
    simp [v3, Nat.mod_eq_of_lt ha3, Nat.mod_eq_of_lt hb3] at hv
    exact hv
  · intro i hi
    interval_cases i <;> simp [v3, A3]

theorem solution : Audit.A3222.claim_62 ↔ Audit.A3222s62.claim_1 := by
  constructor
  · intro h62
    have hres := h62 (Fin 3) (Fin 3) A3 H3 pos3 inc3 line3
    have hbip : ∀ n v, Audit.A3222.sgCycle A3 n v → Even n := hres.1
    have heven : Even 3 := hbip 3 v3 cycle3
    obtain ⟨k, hk⟩ := heven
    omega
  · intro h1
    exfalso
    have hd := h1
      { Graph := Fin 3
        Bipartite := False
        MaximumDegreeAtMostTwo := False
        PositiveEqualsUnsigned := False
        NegativeEqualsUnsigned := False
        LaplacianEqualsSignless := False }
    exact hd.2.1

end Sub.S3222s62
