import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748

open Finset Module Submodule
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {k : ℕ}
variable (C : ι → Fin k → K)

noncomputable def space (S : Finset ι) : Submodule K (Fin k → K) :=
  Submodule.span K (C '' (S : Set ι))

noncomputable def rk (S : Finset ι) := finrank K (space C S)

noncomputable def nz {α : Type} [Fintype α] (x : α → K) := univ.filter fun i => x i ≠ 0

def enc (x : Fin k → K) (i : ι) : K := C i ⬝ᵥ x

def distAtLeast (d : ℕ) : Prop := ∀ x : Fin k → K, x ≠ 0 → d ≤ (nz (enc C x)).card

def exactDist (d : ℕ) : Prop :=
  distAtLeast C d ∧ ∃ x, x ≠ 0 ∧ (nz (enc C x)).card = d

def isCode (d : ℕ) : Prop := 0 < k ∧ 0 < d ∧ rk C univ = k ∧ distAtLeast C d

def fullBelow (d : ℕ) : Prop :=
  ∀ S : Finset ι, rk C S < k → S.card + d ≤ Fintype.card ι

omit [Fintype ι] [DecidableEq ι] in
theorem mem_space {S : Finset ι} {i : ι} (hi : i ∈ S) : C i ∈ space C S :=
  Submodule.subset_span ⟨i,hi,rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem space_le {S : Finset ι} {W : Submodule K (Fin k → K)} :
    space C S ≤ W ↔ ∀ i ∈ S, C i ∈ W := by
  constructor
  · exact fun h i hi => h (mem_space C hi)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi

omit [Fintype ι] [DecidableEq ι] in
theorem space_mono {S T : Finset ι} (h : S ⊆ T) : space C S ≤ space C T :=
  (space_le C).mpr fun _ hi => mem_space C (h hi)

omit [Fintype ι] [DecidableEq ι] in
theorem rk_mono {S T : Finset ι} (h : S ⊆ T) : rk C S ≤ rk C T :=
  Submodule.finrank_mono (space_mono C h)

omit [Fintype ι] [DecidableEq ι] in
theorem rk_le (S : Finset ι) : rk C S ≤ k := by
  simpa [rk,finrank_pi] using Submodule.finrank_le (space C S)

omit [Fintype ι] [DecidableEq ι] in
theorem rk_card (S : Finset ι) : rk C S ≤ S.card := by
  rw [rk,space,Set.image_eq_range]
  have h := finrank_range_le_card (R := K) (fun i : S => C i)
  rw [Fintype.card_coe] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
theorem rk_full (S : Finset ι) : rk C S = k ↔ space C S = ⊤ := by
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi,Fintype.card_fin]
    exact h
  · intro h
    rw [rk,h,finrank_top,finrank_pi,Fintype.card_fin]

omit [Fintype ι] in
theorem space_union (S T : Finset ι) : space C (S ∪ T) = space C S ⊔ space C T := by
  rw [space,coe_union,Set.image_union,Submodule.span_union]
  rfl

omit [Fintype ι] in
theorem rk_subadd (S T : Finset ι) : rk C (S ∪ T) ≤ rk C S + rk C T := by
  rw [rk,space_union, rk, rk, ← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

omit [Fintype ι] in
theorem rk_growth {S T : Finset ι} (h : S ⊆ T) :
    rk C T + S.card ≤ rk C S + T.card := by
  have hh := (rk_subadd C S (T \ S)).trans (Nat.add_le_add_left (rk_card C _) _)
  rw [union_sdiff_of_subset h,card_sdiff_of_subset h] at hh
  have := card_le_card h
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem rk_empty : rk C ∅ = 0 := by simpa using rk_card C ∅

omit [Fintype ι] [DecidableEq ι] in
theorem zero_iff {S : Finset ι} {x : Fin k → K} :
    (∀ i ∈ S, enc C x i = 0) ↔ space C S ≤ LinearMap.ker (dotProductEquiv K (Fin k) x) := by
  rw [space_le]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [enc,dotProduct_comm,LinearMap.mem_ker]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem rk_deficient (S : Finset ι) : rk C S < k ↔
    ∃ x : Fin k → K, x ≠ 0 ∧ ∀ i ∈ S, enc C x i = 0 := by
  rw [lt_iff_le_and_ne,and_iff_right (rk_le C S),ne_eq,rk_full]
  constructor
  · intro h
    obtain ⟨f,hf,hker⟩ := (space C S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
    obtain ⟨x,rfl⟩ := (dotProductEquiv K (Fin k)).surjective f
    exact ⟨x, fun h0 => hf (by rw [h0,map_zero]), (zero_iff C).mpr hker⟩
  · rintro ⟨x,hx,h⟩ he
    have hz := (zero_iff C).mp h
    rw [he,top_le_iff,LinearMap.ker_eq_top] at hz
    exact hx ((dotProductEquiv K (Fin k)).map_eq_zero_iff.mp hz)

omit [DecidableEq ι] in
theorem mem_nz {x : ι → K} {i : ι} : i ∈ nz x ↔ x i ≠ 0 := by simp [nz]

theorem distance_iff (d : ℕ) : distAtLeast C d ↔ fullBelow C d := by
  constructor
  · intro h S hS
    obtain ⟨x,hx,h0⟩ := (rk_deficient C S).mp hS
    have hsub : S ⊆ (nz (enc C x))ᶜ :=
      fun i hi => mem_compl.mpr (fun he => mem_nz.mp he (h0 i hi))
    have hh := card_le_card hsub
    have hm := card_add_card_compl (nz (enc C x))
    have hd := h x hx
    omega
  · intro h x hx
    let T := nz (enc C x)
    have hr : rk C Tᶜ < k := (rk_deficient C _).mpr ⟨x,hx,fun i hi => by
      by_contra hn
      exact (mem_compl.mp hi) (mem_nz.mpr hn)⟩
    have hT := h _ hr
    have := card_add_card_compl T
    change d ≤ T.card
    omega

omit [Fintype ι] in
theorem rk_insert {S : Finset ι} {i : ι} (hi : C i ∉ space C S) :
    rk C (insert i S) = rk C S + 1 := by
  rw [rk,show insert i S = S ∪ {i} by ext; simp,space_union]
  have h : space C {i} = K ∙ C i := by simp [space]
  rw [h,Submodule.finrank_sup_span_singleton hi]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem find_new {S T : Finset ι} (h : rk C S < rk C T) :
    ∃ i ∈ T, C i ∉ space C S := by
  by_contra! hn
  exact (not_le.mpr h) (Submodule.finrank_mono ((space_le C).mpr hn))

omit [Fintype ι] in
theorem extend_rk {S T : Finset ι} {m : ℕ} (h : S ⊆ T) (hs : rk C S ≤ m)
    (ht : m ≤ rk C T) :
    ∃ U, S ⊆ U ∧ U ⊆ T ∧ rk C U = m ∧ U.card + rk C S = S.card + m := by
  induction m, hs using Nat.le_induction with
  | base => exact ⟨S,Subset.rfl,h,rfl,rfl⟩
  | succ m _ ih =>
    obtain ⟨U,hSU,hUT,hu,hu'⟩ := ih (by omega)
    obtain ⟨i,hi,hnew⟩ := find_new C (show rk C U < rk C T by omega)
    have hn : i ∉ U := fun hm => hnew (mem_space C hm)
    refine ⟨insert i U,hSU.trans (subset_insert _ _),insert_subset hi hUT,?_,?_⟩
    · rw [rk_insert C hnew,hu]
    rw [card_insert_of_notMem hn]
    omega

omit [Fintype ι] in
theorem columns_basis (S : Finset ι) : ∃ T, T ⊆ S ∧ T.card = rk C S ∧ space C T = space C S := by
  obtain ⟨T,_,ht,he,hf⟩ := extend_rk C (empty_subset S)
    (show rk C ∅ ≤ rk C S by simp [rk_empty]) le_rfl
  rw [rk_empty,card_empty,zero_add,add_zero] at hf
  exact ⟨T,ht,hf,Submodule.eq_of_le_of_finrank_eq (space_mono C ht) he⟩

omit [Fintype ι] [DecidableEq ι] in
theorem sum_mem_space (S : Finset ι) (a : ι → K) :
    ∑ i ∈ S, a i • C i ∈ space C S :=
  (space C S).sum_mem fun _ hi => (space C S).smul_mem _ (mem_space C hi)

omit [Fintype ι] in
theorem mem_comb {S : Finset ι} {x : Fin k → K} :
    x ∈ space C S ↔ ∃ a : ι → K, (∑ i ∈ S, a i • C i) = x := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun K).mp h
    let b : ι → K := fun i => if hi : i ∈ S then a ⟨i,hi⟩ else 0
    refine ⟨b,?_⟩
    rw [← S.sum_attach (fun i => b i • C i)]
    change (∑ i : S, b i • C i) = x
    simpa [b] using ha
  · rintro ⟨a,rfl⟩
    exact sum_mem_space C S a

def threshold_characterization : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), 0 < k → rk C univ = k →
    ∀ d : ℕ, 0 < d → d ≤ Fintype.card ι →
    (distAtLeast C d ↔ ∀ S : Finset ι, rk C S ≤ k-1 → S.card ≤ Fintype.card ι - d)

theorem prove_threshold_characterization : threshold_characterization := by
  intro K f fk ι fi di k C hk hf d hd hdn
  rw [distance_iff,fullBelow]
  exact forall_congr' fun S => by omega

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), 0 < k → rk C univ = k →
    ∀ d : ℕ, 0 < d → d ≤ Fintype.card ι →
    (exactDist C d ↔ ∀ S : Finset ι, rk C S ≤ k-1 → S.card ≤ Fintype.card ι - d)

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let C : Fin 3 → Fin 1 → ZMod 2 := fun _ _ => 1
  have hw (x : Fin 1 → ZMod 2) (hx : x ≠ 0) : (nz (enc C x)).card = 3 := by
    have h0 : x 0 ≠ 0 := fun h => hx (funext fun i => by
      rw [Subsingleton.elim i 0]; exact h)
    have he : nz (enc C x) = univ := by
      ext i
      simp [mem_nz,enc,dotProduct,C,h0]
    simp [he]
  have hd : distAtLeast C 2 := fun x hx => by rw [hw x hx]; decide
  have hf : rk C univ = 1 := by
    have hl := rk_le C univ
    by_contra hn
    have := (distance_iff C 2).mp hd univ (by omega)
    simp at this
  have ht := (prove_threshold_characterization (ZMod 2) (Fin 3) 1 C (by decide)
    hf 2 (by decide) (by simp)).mp hd
  obtain ⟨x,hx,he⟩ := ((h (ZMod 2) (Fin 3) 1 C (by decide) hf 2 (by decide) (by simp)).mpr ht).2
  rw [hw x hx] at he
  contradiction

def recover (i : ι) (r : ℕ) : Prop := ∃ R : Finset ι, i ∉ R ∧ R.card ≤ r ∧ C i ∈ space C R

def atCost (i : ι) (r : ℕ) : Prop := recover C i r ∧ ∀ s : ℕ, recover C i s → r ≤ s

noncomputable def shortSet (r : ℕ) := univ.filter fun i => recover C i r

def info (r : ℕ) : Prop := rk C (shortSet C r) = k

def every (r : ℕ) : Prop := ∀ i, recover C i r

def dep (T : Finset ι) : Prop :=
  T.Nonempty ∧ ∃ a : ι → K, (∀ i ∈ T, a i ≠ 0) ∧ (∑ i ∈ T, a i • C i) = 0

def edge (r : ℕ) (T : Finset ι) : Prop := T.card ≤ r+1 ∧ dep C T

omit [Fintype ι] in
theorem dep_mem {T : Finset ι} {i : ι} (h : dep C T) (hi : i ∈ T) :
    C i ∈ space C (T.erase i) := by
  obtain ⟨_,a,ha,hz⟩ := h
  have hh := sum_erase_add T (fun j => a j • C j) hi
  rw [hz,add_comm,add_eq_zero_iff_eq_neg] at hh
  apply ((space C (T.erase i)).smul_mem_iff (ha i hi)).mp
  rw [hh]
  exact (space C _).neg_mem (sum_mem_space C _ a)

omit [Fintype ι] in
theorem recover_edge {i : ι} {r : ℕ} : recover C i r ↔ ∃ T, edge C r T ∧ i ∈ T := by
  constructor
  · rintro ⟨R,hi,hR,hc⟩
    obtain ⟨a,ha⟩ := (mem_comb C).mp hc
    let T := R.filter fun j => a j ≠ 0
    have hin : i ∉ T := fun h => hi (mem_filter.mp h).1
    let b := fun j => if j = i then (-1:K) else a j
    have he (j) (hj : j ∈ T) : b j = a j := by
      exact ite_eq_right (fun hh : j = i => hin (hh ▸ hj))
    refine ⟨insert i T, ⟨?_,insert_nonempty _ _,b,?_,?_⟩,mem_insert_self _ _⟩
    · rw [card_insert_of_notMem hin]
      exact Nat.add_le_add_right ((card_filter_le _ _).trans hR) _
    · intro j hj
      rcases mem_insert.mp hj with rfl|ht
      · simp [b]
      rw [he _ ht]
      exact (mem_filter.mp ht).2
    · rw [sum_insert hin,show b i = -1 by simp [b],
        sum_congr rfl (fun j hj => congrArg (fun t : K => t • C j) (he j hj))]
      have ht : (∑ j ∈ T, a j • C j) = C i := by
        apply Eq.trans _ ha
        exact sum_filter_of_ne (fun j _ hj h0 => hj (by simp [h0]))
      rw [ht,neg_one_smul,neg_add_cancel]
  · rintro ⟨T,⟨ht,h⟩,hi⟩
    refine ⟨T.erase i,notMem_erase _ _,?_,dep_mem C h hi⟩
    have := card_erase_add_one hi
    omega

omit [Fintype ι] in
theorem dep_erase {T : Finset ι} {i : ι} (h : dep C T) (hi : i ∈ T) :
    space C (T.erase i) = space C T := by
  apply le_antisymm (space_mono C (erase_subset _ _))
  refine (space_le C).mpr fun j hj => ?_
  by_cases hij : j = i
  · exact hij.symm ▸ dep_mem C h hi
  exact mem_space C (mem_erase.mpr ⟨hij,hj⟩)

omit [Fintype ι] in
theorem dep_growth {S T : Finset ι} {i : ι} (h : dep C T) (hi : i ∈ T) (hi' : i ∉ S) :
    rk C (S ∪ T) + S.card + 1 ≤ rk C S + (S ∪ T).card := by
  have hle : S ⊆ (S ∪ T).erase i := by
    intro j hj
    exact mem_erase.mpr ⟨fun hh => hi' (hh ▸ hj),mem_union_left _ hj⟩
  have he : (S ∪ T).erase i = S ∪ T.erase i := by
    rw [erase_union_distrib,erase_eq_of_notMem hi']
  have hs : rk C ((S ∪ T).erase i) = rk C (S ∪ T) := by
    rw [he,rk,space_union,dep_erase C h hi,← space_union]
    rfl
  have hh := rk_growth C hle
  have hc := card_erase_add_one (mem_union_right S hi)
  omega

omit [Fintype ι] in
theorem dep_rk {T : Finset ι} (h : dep C T) : rk C T < T.card := by
  obtain ⟨i,hi⟩ := h.1
  have hh := rk_card C (T.erase i)
  rw [rk,dep_erase C h hi] at hh
  have := card_erase_add_one hi
  unfold rk
  omega

omit [Fintype ι] in
theorem edge_rk {T : Finset ι} {r : ℕ} (h : edge C r T) : rk C T ≤ r :=
  Nat.le_of_lt_succ ((dep_rk C h.2).trans_le h.1)

omit [DecidableEq ι] in
theorem mem_short {i : ι} {r : ℕ} : i ∈ shortSet C r ↔ recover C i r := by simp [shortSet]

def claim_2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d, 2 ≤ d → isCode C d → ∀ i,
    rk C (univ.erase i) = k ∧ recover C i k

theorem prove_claim_2 : claim_2 := by
  intro K f fk ι fi di k C d hd hc i
  have hh := (distance_iff C d).mp hc.2.2.2
  have hr : rk C (univ.erase i) = k := by
    refine le_antisymm (rk_le C _) (le_of_not_gt fun h => ?_)
    have h1 := hh _ h
    have h2 := card_erase_add_one (mem_univ i)
    rw [card_univ] at h2
    omega
  obtain ⟨T,ht,hs,he⟩ := columns_basis C (univ.erase i)
  exact ⟨hr,T,fun hi => notMem_erase _ _ (ht hi), (hs.trans hr).le,by
    rw [he,(rk_full C _).mp hr]; exact Submodule.mem_top⟩

def claim_3 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ r, info C r →
    ∃ I : Finset ι, I.card = k ∧ rk C I = k ∧ ∀ i ∈ I, recover C i r

theorem prove_claim_3 : claim_3 := by
  intro K f fk ι fi di k C r h
  obtain ⟨I,hI,hc,he⟩ := columns_basis C (shortSet C r)
  exact ⟨I,hc.trans h, by rw [rk,he];exact h,fun _ hi => (mem_short C).mp (hI hi)⟩

def claim_4 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ r,
    (every C r ↔ ∀ i, ∃ T, edge C r T ∧ i ∈ T) ∧
    (info C r ↔ rk C (univ.filter fun i => ∃ T, edge C r T ∧ i ∈ T) = k)

theorem prove_claim_4 : claim_4 := by
  intro K f fk ι fi di k C r
  constructor
  · exact forall_congr' fun _ => recover_edge C
  · have h : shortSet C r = (univ.filter fun i => ∃ T, edge C r T ∧ i ∈ T) := by
      ext i
      rw [mem_short,recover_edge]
      simp
    rw [info,h]

def inDual (a : ι → K) : Prop := ∀ x, a ⬝ᵥ enc C x = 0

omit [DecidableEq ι] in
theorem dot_check (a : ι → K) : inDual C a ↔ (∑ i, a i • C i) = 0 := by
  rw [inDual,← dotProduct_eq_zero_iff]
  simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul]
  rfl

omit [DecidableEq ι] in
theorem sum_support (a : ι → K) :
    (∑ i ∈ nz a, a i • C i) = ∑ i, a i • C i :=
  sum_filter_of_ne fun i _ hi h => hi (by simp [h])

omit [DecidableEq ι] in
theorem nz_empty {a : ι → K} : nz a = ∅ ↔ a = 0 := by
  simp [Finset.eq_empty_iff_forall_notMem,mem_nz,funext_iff]

omit [DecidableEq ι] in
theorem dep_dual {T : Finset ι} : dep C T ↔
    ∃ a : ι → K, a ≠ 0 ∧ inDual C a ∧ nz a = T := by
  constructor
  · rintro ⟨ht,a,ha,h⟩
    let b := fun i => if i ∈ T then a i else 0
    have he : nz b = T := by
      ext i
      rw [mem_nz]
      by_cases hi : i ∈ T
      · simp [b,hi,ha i hi]
      simp [b,hi]
    refine ⟨b,fun hz => ht.ne_empty (he.symm.trans (nz_empty.mpr hz)),?_,he⟩
    rw [dot_check,← sum_support,he]
    exact (sum_congr rfl fun i hi => by simp [b,hi]).trans h
  · rintro ⟨a,ha,hd,rfl⟩
    refine ⟨nonempty_iff_ne_empty.mpr (mt nz_empty.mp ha), a, fun _ hi => mem_nz.mp hi,?_⟩
    rw [sum_support]
    exact (dot_check C a).mp hd

def claim_5 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ (r : ℕ) (T : Finset ι),
    edge C r T ↔ ∃ a : ι → K, a ≠ 0 ∧ inDual C a ∧ nz a = T ∧ (nz a).card ≤ r+1

theorem prove_claim_5 : claim_5 := by
  intro K f fk ι fi di k C r T
  rw [edge,dep_dual]
  constructor
  · rintro ⟨hc,a,hz,hd,rfl⟩
    exact ⟨a,hz,hd,rfl,hc⟩
  rintro ⟨a,hz,hd,rfl,hc⟩
  exact ⟨hc,a,hz,hd,rfl⟩

omit [DecidableEq ι] in
theorem all_info {r : ℕ} (h : every C r) (hc : rk C univ = k) : info C r := by
  unfold info
  rw [show shortSet C r = univ from eq_univ_of_forall fun i => (mem_short C).mpr (h i)]
  exact hc

omit [DecidableEq ι] in
theorem info_set {r : ℕ} {I : Finset ι} (hI : rk C I = k)
    (h : ∀ i ∈ I, recover C i r) : info C r := by
  have hl : I ⊆ shortSet C r := fun i hi => (mem_short C).mpr (h i hi)
  exact le_antisymm (rk_le C _) (hI.symm.trans_le (rk_mono C hl))

theorem step_available {r : ℕ} (h : info C r) {S : Finset ι} (hS : rk C S < k) :
    ∃ T, edge C r T ∧ ∃ i ∈ T, C i ∉ space C S := by
  obtain ⟨i,hi,hi'⟩ := find_new C (hS.trans_eq (show k = rk C (shortSet C r) from Eq.symm h))
  obtain ⟨T,hT,ht⟩ := (recover_edge C).mp ((mem_short C).mp hi)
  exact ⟨T,hT,i,ht,hi'⟩

theorem grow_deps {r : ℕ} (hi : info C r) (S : Finset ι) (t : ℕ)
    (ht : rk C S + t*r < k) :
    ∃ U, S ⊆ U ∧ rk C U ≤ rk C S + t*r ∧ rk C U + S.card + t ≤ U.card + rk C S := by
  induction t with
  | zero => exact ⟨S,Subset.rfl,by simp,by omega⟩
  | succ t ih =>
    rw [Nat.succ_mul] at ht
    obtain ⟨U,hSU,hu,hu'⟩ := ih (by omega)
    obtain ⟨T,hT,i,hj,hnew⟩ := step_available C hi (show rk C U < k by omega)
    have hne : i ∉ U := fun h => hnew (mem_space C h)
    have h1 := dep_growth C hT.2 hj hne
    have h2 := rk_subadd C U T
    have h3 := edge_rk C hT
    refine ⟨U ∪ T,hSU.trans subset_union_left,?_,?_⟩
    · rw [Nat.succ_mul]; omega
    omega

theorem pack_below {r d : ℕ} (hc : isCode C d) (hi : info C r) (S : Finset ι) (t : ℕ)
    (ht : rk C S + t*r < k) :
    k + d + t + S.card ≤ Fintype.card ι + 1 + rk C S := by
  obtain ⟨U,_,hu,hu'⟩ := grow_deps C hi S t ht
  have hk := hc.2.2.1
  obtain ⟨W,_,_,hw,hw'⟩ := extend_rk C (subset_univ U) (m := k-1)
    (by omega) (by omega)
  have hn := (distance_iff C d).mp hc.2.2.2 W (by omega)
  omega

theorem ceil_le {a b r : ℕ} (hr : 0 < r) : a ⌈/⌉ r ≤ b ↔ a ≤ b*r := by
  rw [Nat.ceilDiv_eq_add_pred_div,Nat.div_le_iff_le_mul hr]
  omega

theorem ceil_lt {a b r : ℕ} (hr : 0 < r) : b < a ⌈/⌉ r ↔ b*r < a := by
  rw [← not_le,ceil_le hr,not_le]

theorem ceil_eq_of_dvd {r k : ℕ} (hr : 0 < r) (h : r ∣ k) : k ⌈/⌉ r = k/r := by
  have hh := Nat.div_mul_cancel h
  apply le_antisymm ((ceil_le hr).mpr hh.ge)
  have hl := (ceil_le (a := k) hr).mp le_rfl
  exact Nat.le_of_mul_le_mul_right (hh.trans_le hl) hr

theorem ceil_succ {a r : ℕ} (hr : 0 < r) : (a+1) ⌈/⌉ r = a/r + 1 := by
  rw [Nat.ceilDiv_eq_add_pred_div,show a+1+r-1=a+r by omega,Nat.add_div_right a hr]

theorem lower_r {d r : ℕ} (hc : isCode C d) (hr : 0 < r) (hi : info C r) :
    k + k ⌈/⌉ r + d ≤ Fintype.card ι + 2 := by
  have hk := hc.1
  have ht : rk C ∅ + (k-1)/r*r < k := by
    rw [rk_empty,zero_add]
    have := Nat.div_mul_le_self (k-1) r
    omega
  have hh := pack_below C hc hi _ _ ht
  rw [rk_empty,card_empty] at hh
  have he : k ⌈/⌉ r = (k-1)/r + 1 := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel hk]
    exact ceil_succ hr
  omega

def claim_6 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r : ℕ, isCode C d → 0 < r → info C r →
    k ≤ Fintype.card ι ∧ k ⌈/⌉ r + d ≤ Fintype.card ι - k + 2

theorem prove_claim_6 : claim_6 := by
  intro K f fk ι fi di k C d r hc hr hi
  have hn := (rk_card C univ)
  rw [hc.2.2.1,card_univ] at hn
  have := lower_r C hc hr hi
  omega

def optimalLen (n k r d : ℕ) : Prop := n + 2 = k + k ⌈/⌉ r + d

def structural (k r d n : ℕ) : Prop :=
  0 < r ∧ r ∣ k ∧ r < k ∧ n + 2 = k + k/r + d

theorem dep_budget {d r : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : structural k r d (Fintype.card ι)) {S : Finset ι} (hs : rk C S < k)
    {e : ℕ} (he : rk C S + e ≤ S.card) :
    e*r ≤ rk C S := by
  obtain ⟨hr,hdiv,_,hn⟩ := hp
  let t := (k-1-rk C S)/r
  have ht : rk C S + t*r < k := by
    have hl : t*r ≤ k-1-rk C S := Nat.div_mul_le_self _ _
    omega
  have hlow := pack_below C hc hi S t ht
  have h1 : e+t+1 ≤ k/r := by omega
  have h2 : (e+t+1)*r ≤ k := (Nat.mul_le_mul_right _ h1).trans_eq (Nat.div_mul_cancel hdiv)
  have h3 : k-1-rk C S < (t+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
  rw [add_assoc,Nat.add_mul] at h2
  omega

theorem edge_full {d r : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : structural k r d (Fintype.card ι)) {T : Finset ι} (ht : edge C r T) :
    T.card = r+1 ∧ rk C T = r := by
  have hl := dep_rk C ht.2
  have hg := edge_rk C ht
  have hh := dep_budget C hc hi hp (hg.trans_lt hp.2.2.1) (e := 1) hl
  have hm := ht.1
  rw [one_mul] at hh
  omega

theorem twice_le {r k : ℕ} (_hr : 0 < r) (hd : r ∣ k) (hl : r < k) : 2*r ≤ k := by
  have h : 2 ≤ k/r := by
    change 1 < k/r
    apply Nat.lt_of_mul_lt_mul_right (a := r)
    rwa [one_mul,Nat.div_mul_cancel hd]
  exact (Nat.mul_le_mul_right _ h).trans_eq (Nat.div_mul_cancel hd)

def claim_7 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r : ℕ, isCode C d → info C r →
    structural k r d (Fintype.card ι) →
    (∀ T, edge C r T → T.card = r+1) ∧
    ∀ T U, edge C r T → edge C r U → T ≠ U → Disjoint T U

theorem prove_claim_7 : claim_7 := by
  intro K f fk ι fi di k C d r hc hi hp
  refine ⟨fun T h => (edge_full C hc hi hp h).1,?_⟩
  intro T U ht hu hne
  obtain ⟨hT,htr⟩ := edge_full C hc hi hp ht
  obtain ⟨hU,_⟩ := edge_full C hc hi hp hu
  have hsub : ¬U ⊆ T := fun h => hne (eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hsub
  have h := dep_growth C hu.2 hj hj'
  have he : rk C (T ∪ U) + 2 ≤ (T ∪ U).card := by omega
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hn
  have h₀ := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  have h₁ := card_union_add_card_inter T U
  have h₂ := twice_le hp.1 hp.2.1 hp.2.2.1
  have hh := dep_budget C hc hi hp (show rk C (T ∪ U) < k by omega) he
  omega

noncomputable def edges (r : ℕ) : Finset (Finset ι) := univ.filter (edge C r)

omit [DecidableEq ι] in
theorem mem_edges {r : ℕ} {T : Finset ι} : T ∈ edges C r ↔ edge C r T := by simp [edges]

theorem covered (r : ℕ) : (edges C r).biUnion id = shortSet C r := by
  ext i
  simp only [mem_biUnion,mem_edges,id_eq,mem_short,recover_edge]

omit [Fintype ι] in
theorem rank_blocks (F : Finset (Finset ι)) :
    rk C (F.biUnion id) ≤ ∑ T ∈ F, rk C T := by
  induction F using Finset.induction_on with
  | empty => simp [rk_empty]
  | @insert T F ht ih =>
    rw [biUnion_insert,sum_insert ht]
    exact (rk_subadd C _ _).trans (Nat.add_le_add_left ih _)

theorem blocks_rank {r : ℕ} {F : Finset (Finset ι)} (hf : F ⊆ edges C r) :
    rk C (F.biUnion id) ≤ F.card*r := by
  apply (rank_blocks C F).trans
  apply le_trans (sum_le_sum fun T h => edge_rk C ((mem_edges C).mp (hf h)))
  simp

theorem cost_low {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : structural k r d (Fintype.card ι)) {i : ι} (hit : i ∈ shortSet C r) :
    atCost C i r := by
  refine ⟨(mem_short C).mp hit,?_⟩
  intro s hs
  by_contra! hlt
  obtain ⟨T,⟨ht,hdep⟩,_⟩ := (recover_edge C).mp hs
  have h := (edge_full C hc hi hp (T := T) ⟨by omega,hdep⟩).1
  omega

def smallParams (k r d n : ℕ) : Prop := structural k r d n ∧ d < r+3

variable [Fintype K]

theorem edge_disjoint {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : structural k r d (Fintype.card ι)) :
    ((edges C r : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint id := by
  intro T ht U hu h
  exact (prove_claim_7 K ι k C d r hc hi hp).2 T U ((mem_edges C).mp ht)
    ((mem_edges C).mp hu) h

theorem blocks_card {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : structural k r d (Fintype.card ι)) {F : Finset (Finset ι)} (hf : F ⊆ edges C r) :
    (F.biUnion id).card = F.card*(r+1) := by
  have h : (F : Set (Finset ι)).PairwiseDisjoint id :=
    fun _ ht _ hu hne => edge_disjoint C hc hi hp (hf ht) (hf hu) hne
  rw [card_biUnion h]
  exact (sum_congr rfl (fun T ht => (edge_full C hc hi hp ((mem_edges C).mp (hf ht))).1)).trans
    (by simp)

theorem count_edges {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : smallParams k r d (Fintype.card ι)) :
    (edges C r).card = k/r ∧ (shortSet C r).card = k+k/r ∧
    2 ≤ d ∧ (shortSet C r)ᶜ.card = d-2 := by
  have h1 := blocks_rank C (r := r) (Subset.rfl)
  rw [covered,show rk C (shortSet C r) = k from hi] at h1
  obtain ⟨hs,hd⟩ := hp
  have h2 := blocks_card C hc hi hs (Subset.rfl)
  rw [covered,Nat.mul_add,mul_one] at h2
  obtain ⟨hr,hdiv,hk,hn⟩ := hs
  have hu := card_le_univ (shortSet C r)
  have he := Nat.div_mul_cancel hdiv
  have h3 : k/r ≤ (edges C r).card := Nat.le_of_mul_le_mul_right (he.trans_le h1) hr
  have h4 : (edges C r).card ≤ k/r := by
    by_contra! hlt
    have hh := Nat.mul_le_mul_right r hlt
    rw [Nat.succ_mul,he] at hh
    omega
  have heq := le_antisymm h4 h3
  rw [heq,he] at h2
  rw [card_compl]
  exact ⟨heq,h2,by omega,by omega⟩

def claim_8 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r : ℕ, isCode C d → info C r →
    smallParams k r d (Fintype.card ι) →
    (edges C r).card = k/r ∧ (shortSet C r)ᶜ.card = d-2

theorem prove_claim_8 : claim_8 := by
  intro K f fk ι fi di k C d r hc hi hp
  have hh := count_edges C hc hi hp
  exact ⟨hh.1,hh.2.2.2⟩

theorem no_all_strict {r d : ℕ} (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι))
    (hd : 2 < d) : ¬ every C r := by
  intro h
  have hh := (count_edges C hc (all_info C h hc.2.2.1) hp).2.2.2
  rw [show shortSet C r = univ from eq_univ_of_forall fun i => (mem_short C).mpr (h i),
    compl_univ,card_empty] at hh
  omega

def isolated_without_dimension_gap : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r : ℕ, isCode C d → exactDist C d → 0 < r →
    2 < d → d < r+3 → r ∣ k → Fintype.card ι + 2 = k + k/r + d → ¬every C r

theorem refute_isolated_without_dimension_gap : ¬ isolated_without_dimension_gap := by
  intro h
  let C : Fin 3 → Fin 1 → ZMod 2 := fun _ _ => 1
  have dist : distAtLeast C 3 := by
    intro x hx
    have h0 : x 0 ≠ 0 := fun h => hx (funext fun i => by
      rw [Subsingleton.elim i 0]; exact h)
    have he : nz (enc C x) = univ := by
      ext i
      simp [mem_nz,enc,dotProduct,C,h0]
    simp [he]
  have rk1 : rk C univ = 1 := by
    have h1 := (distance_iff C _).mp dist
    have h2 := rk_le C univ
    by_contra hn
    have := h1 univ (by omega)
    simp at this
  have hd : exactDist C 3 := by
    let x : Fin 1 → ZMod 2 := fun _ => 1
    have hx : x ≠ 0 := by intro h; have := congrFun h 0; simp [x] at this
    refine ⟨dist,x,hx,le_antisymm ?_ (dist x hx)⟩
    simpa using card_le_univ (nz (enc C x))
  refine h (ZMod 2) (Fin 3) 1 C 3 1 ⟨by decide, by decide,rk1,dist⟩ hd (by decide)
    (by decide) (by decide) (by decide) (by simp) ?_
  intro i
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨{j},by simp [hj.symm],by simp,mem_space C (i := j) (mem_singleton_self j)⟩

def claim_9 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r : ℕ, isCode C d → exactDist C d → 0 < r →
    2 < d → d < r+3 → r ∣ k → Fintype.card ι + 2 = k + k/r + d → ¬every C r

theorem refute_claim_9 : ¬ claim_9 := refute_isolated_without_dimension_gap

noncomputable def rowSet (r : ℕ) (T : Finset ι) : Finset ι := T ∪ (shortSet C r)ᶜ

theorem blocks_except {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : smallParams k r d (Fintype.card ι)) {T : Finset ι} (ht : T ∈ edges C r) :
    let U := ((edges C r).erase T).biUnion id
    Disjoint T U ∧ T ∪ U = shortSet C r ∧ Uᶜ = rowSet C r T ∧
    rk C U + r ≤ k ∧ k/r - 1 + rk C U ≤ U.card := by
  intro U
  let F := (edges C r).erase T
  have hf : F ⊆ edges C r := erase_subset _ _
  have hd : Disjoint T U := (disjoint_biUnion_right _ _ _).mpr fun i h =>
    edge_disjoint C hc hi hp.1 ht (mem_erase.mp h).2 (mem_erase.mp h).1.symm
  have hu : T ∪ U = shortSet C r := by
    change id T ∪ ((edges C r).erase T).biUnion id = _
    rw [← biUnion_insert,insert_erase ht,covered]
  have he : Uᶜ = rowSet C r T := by
    rw [rowSet,← hu]
    ext i
    simp only [mem_compl,mem_union]
    have hne : i ∈ T → i ∉ U := fun h => Finset.disjoint_left.mp hd h
    tauto
  have hsize : F.card = k/r-1 := by
    rw [show F = _ from rfl,card_erase_of_mem ht,(count_edges C hc hi hp).1]
  have hh : rk C U ≤ F.card*r := blocks_rank C hf
  have hcU : U.card = F.card*(r+1) := blocks_card C hc hi hp.1 hf
  have hmul : F.card*r + r = k := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,show F.card + 1 = k/r from (card_erase_add_one ht).trans
      (count_edges C hc hi hp).1,Nat.div_mul_cancel hp.1.2.1]
  rw [Nat.mul_add,mul_one] at hcU
  exact ⟨hd,hu,he,by omega,by omega⟩

omit [Fintype K] [Fintype ι] in
theorem redundant_insert {S : Finset ι} {i : ι} (h : C i ∈ space C S) :
    rk C (insert i S) = rk C S := by
  have hs : space C (insert i S) = space C S := by
    refine le_antisymm ((space_le C).mpr ?_) (space_mono C (subset_insert _ _))
    intro j hj
    rcases mem_insert.mp hj with rfl|hv
    · exact h
    exact mem_space C hv
  rw [rk,hs]
  rfl

theorem row_need {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : smallParams k r d (Fintype.card ι)) {T : Finset ι} (ht : T ∈ edges C r)
    {i : ι} (hrow : i ∈ rowSet C r T) {R : Finset ι} (hni : i ∉ R) (hrec : C i ∈ space C R) :
    r ≤ (R ∩ rowSet C r T).card := by
  let U := ((edges C r).erase T).biUnion id
  obtain ⟨_,_,he,hr,hcU⟩ := blocks_except C hc hi hp ht
  change Uᶜ = _ at he
  change rk C U + r ≤ k at hr
  change k/r - 1 + rk C U ≤ U.card at hcU
  rw [← he] at hrow ⊢
  let S := R ∩ Uᶜ
  have hn : i ∉ U ∪ S := by
    simp only [mem_union,not_or,S,mem_inter]
    exact ⟨mem_compl.mp hrow,fun hh => hni hh.1⟩
  have hsu : R ⊆ U ∪ S := by
    intro j hj
    by_cases h : j ∈ U
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_inter.mpr ⟨hj,mem_compl.mpr h⟩)
  have hdis : Disjoint U S := Finset.disjoint_left.mpr fun _ h hh => mem_compl.mp (mem_inter.mp hh).2 h
  have h1 := (rk_subadd C U S).trans (Nat.add_le_add_left (rk_card C S) _)
  have h2 := redundant_insert C ((space_mono C hsu) hrec)
  by_contra! h
  change S.card < r at h
  have h3 : rk C (insert i (U ∪ S)) < k := by omega
  have h4 : rk C (insert i (U ∪ S)) + k/r ≤ (insert i (U ∪ S)).card := by
    rw [card_insert_of_notMem hn,card_union_of_disjoint hdis]
    omega
  have hu := dep_budget C hc hi hp.1 h3 h4
  rw [Nat.div_mul_cancel hp.1.2.1] at hu
  omega

theorem restricted_count (L : Finset ι) {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : smallParams k r d (Fintype.card ι)) :
    ∑ T ∈ edges C r, (L ∩ T).card = (L ∩ shortSet C r).card := by
  rw [← covered, inter_biUnion, card_biUnion]
  · rfl
  intro T ht U hu h
  exact (edge_disjoint C hc hi hp.1 ht hu h).mono inter_subset_right inter_subset_right

noncomputable def parityFloor (k r d : ℕ) : ℕ := k - (k/r-1)*(d-3)

theorem outside_cost {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hp : smallParams k r d (Fintype.card ι)) {i : ι} (hh : i ∉ shortSet C r)
    {R : Finset ι} (hni : i ∉ R) (hrec : C i ∈ space C R) :
    parityFloor k r d ≤ R.card := by
  let global := (shortSet C r)ᶜ
  have hg : R ∩ global ⊆ global.erase i := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨fun h => hni (h ▸ ha),hb⟩
  have hn : (R ∩ global).card ≤ d-3 := by
    apply le_trans (card_le_card hg)
    rw [card_erase_of_mem (mem_compl.mpr hh),show global.card = d-2 from
      (count_edges C hc hi hp).2.2.2]
    omega
  have hrow (T) (ht : T ∈ edges C r) : r ≤ (R ∩ T).card + (R ∩ global).card := by
    have h := row_need C hc hi hp ht (mem_union_right _ (mem_compl.mpr hh)) hni hrec
    rw [rowSet,inter_union_distrib_left] at h
    exact h.trans (card_union_le _ _)
  have hs := sum_le_sum hrow
  rw [sum_add_distrib,restricted_count C R hc hi hp,sum_const,sum_const,
    (count_edges C hc hi hp).1,smul_eq_mul,smul_eq_mul,Nat.div_mul_cancel hp.1.2.1] at hs
  have hq : 1 ≤ k/r := (Nat.le_div_iff_mul_le hp.1.1).mpr (by
    rw [one_mul]; exact hp.1.2.2.1.le)
  have htotal : (R ∩ shortSet C r).card + (R ∩ global).card = R.card := by
    have he : R ∩ global = R \ shortSet C r := by ext; simp [global]
    rw [he,card_inter_add_card_sdiff]
  have hle := Nat.mul_le_mul_left (k/r-1) hn
  have hfact : k/r*(R ∩ global).card =
      (k/r-1)*(R ∩ global).card + (R ∩ global).card := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hq]
  unfold parityFloor
  omega

noncomputable def units (B : Fin k ↪ ι) : Finset ι := univ.image B

def systematic (B : Fin k ↪ ι) : Prop := ∀ j, C (B j) = Pi.single j 1

def systematicInfo (B : Fin k ↪ ι) (r : ℕ) : Prop :=
  systematic C B ∧ ∀ j, recover C (B j) r

def partition3 (I L H : Finset ι) : Prop :=
  Disjoint I L ∧ Disjoint I H ∧ Disjoint L H ∧ I ∪ L ∪ H = univ

def canonical (B : Fin k ↪ ι) (r d : ℕ) : Prop :=
  systematic C B ∧ ∃ L H : Finset ι, partition3 (units B) L H ∧
    L.card = k/r ∧ H.card = d-2 ∧
    (∀ i ∈ L, (nz (C i)).card = r) ∧
    ((L : Set ι).PairwiseDisjoint fun i => nz (C i)) ∧
    (L.biUnion fun i => nz (C i)) = univ ∧
    ∀ i ∈ H, (nz (C i)).card = k

omit [Fintype K] [Fintype ι] in
theorem unit_mem (B : Fin k ↪ ι) (j : Fin k) : B j ∈ units B :=
  mem_image.mpr ⟨j,mem_univ _,rfl⟩

omit [Fintype K] [Fintype ι] in
theorem units_card (B : Fin k ↪ ι) : (units B).card = k := by
  rw [units,card_image_of_injective _ B.injective,card_univ,Fintype.card_fin]

omit [Fintype K] [Fintype ι] in
theorem units_rank {B : Fin k ↪ ι} (hs : systematic C B) : rk C (units B) = k := by
  apply le_antisymm (rk_le C _) (le_of_not_gt fun h => ?_)
  obtain ⟨x,hx,h0⟩ := (rk_deficient C _).mp h
  apply hx
  ext j
  have ht := h0 (B j) (unit_mem B j)
  rwa [enc,hs,single_dotProduct,one_mul] at ht

omit [Fintype K] in
theorem units_subset {B : Fin k ↪ ι} {r : ℕ} (hs : systematicInfo C B r) :
    units B ⊆ shortSet C r := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact (mem_short C).mpr (hs.2 j)

omit [Fintype K] in
theorem sys_info {B : Fin k ↪ ι} {r : ℕ} (hs : systematicInfo C B r) :
    info C r :=
  le_antisymm (rk_le C _) ((units_rank C hs.1).symm.trans_le (rk_mono C (units_subset C hs)))

noncomputable def light (B : Fin k ↪ ι) (r : ℕ) := shortSet C r \ units B

omit [Fintype K] in
theorem split3 {B : Fin k ↪ ι} {r : ℕ} (hs : systematicInfo C B r) :
    partition3 (units B) (light C B r) (shortSet C r)ᶜ := by
  have h := units_subset C hs
  rw [partition3,light,union_sdiff_of_subset h,sup_compl_eq_top]
  refine ⟨disjoint_sdiff_self_right,?_,?_,rfl⟩
  · exact Finset.disjoint_left.mpr fun i hi hu => mem_compl.mp hu (h hi)
  exact Finset.disjoint_left.mpr fun i hi hu => mem_compl.mp hu (mem_sdiff.mp hi).1

theorem light_card {B : Fin k ↪ ι} {r d : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) :
    (light C B r).card = k/r := by
  rw [light,card_sdiff_of_subset (units_subset C hs),
    (count_edges C hc (sys_info C hs) hp).2.1,units_card,Nat.add_sub_cancel_left]

omit [Fintype K] in
theorem edge_light {B : Fin k ↪ ι} {r : ℕ} (hs : systematic C B)
    {T : Finset ι} (ht : T ∈ edges C r) : 1 ≤ (light C B r ∩ T).card := by
  have he := (mem_edges C).mp ht
  have hnot : ¬T ⊆ units B := by
    intro h
    have hh := rk_growth C h
    rw [units_rank C hs,units_card] at hh
    have h1 := dep_rk C he.2
    omega
  obtain ⟨i,hi,hb⟩ := not_subset.mp hnot
  have hm : i ∈ shortSet C r :=
    (mem_short C).mpr ((recover_edge C).mpr ⟨T,he,hi⟩)
  exact card_pos.mpr ⟨i,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hm,hb⟩,hi⟩⟩

theorem only_light {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) {T : Finset ι} (ht : T ∈ edges C r) :
    (light C B r ∩ T).card = 1 := by
  have hi := sys_info C hs
  have le (U) (hu : U ∈ edges C r) := edge_light C hs.1 hu
  have he : (∑ _ ∈ edges C r, 1) = ∑ U ∈ edges C r, (light C B r ∩ U).card := by
    rw [restricted_count C _ hc hi hp,sum_const,smul_eq_mul,mul_one,(count_edges C hc hi hp).1]
    have hsub : light C B r ⊆ shortSet C r := sdiff_subset
    rw [inter_eq_left.mpr hsub,light_card C hs hc hp]
  exact ((sum_eq_sum_iff_of_le le).mp he T ht).symm

theorem single_parity {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) {T : Finset ι} (ht : T ∈ edges C r)
    {i : ι} (hil : i ∈ light C B r) (hit : i ∈ T) : T.erase i ⊆ units B := by
  have hh := only_light C hs hc hp ht
  obtain ⟨a,ha⟩ := card_eq_one.mp hh
  have he (x) (hx : x ∈ light C B r) (htx : x ∈ T) : x = a := by
    have := mem_inter.mpr ⟨hx,htx⟩
    rwa [ha,mem_singleton] at this
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  by_contra hn
  have hjl : j ∈ light C B r := mem_sdiff.mpr
    ⟨(mem_short C).mpr ((recover_edge C).mpr ⟨T,(mem_edges C).mp ht,hj⟩),hn⟩
  exact hne ((he j hjl hj).trans (he i hil hit).symm)

omit [Fintype K] [Fintype ι] in
theorem basis_entry {B : Fin k ↪ ι} (hs : systematic C B) {i : ι}
    (hi : i ∈ units B) (j : Fin k) :
    C i j = if i = B j then 1 else 0 := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  rw [hs a]
  simp [Pi.single_apply,eq_comm]

omit [Fintype K] [Fintype ι] in
theorem basis_dep {B : Fin k ↪ ι} (hs : systematic C B) {T : Finset ι} (ht : dep C T)
    {i : ι} (hi : i ∈ T) (hn : i ∉ units B) (hB : T.erase i ⊆ units B) (j : Fin k) :
    C i j ≠ 0 ↔ B j ∈ T := by
  obtain ⟨_,a,ha,he⟩ := ht
  have hs' : (∑ x ∈ T.erase i, a x • C x) j =
      if B j ∈ T.erase i then a (B j) else 0 := by
    rw [Finset.sum_apply j (T.erase i) (fun x => a x • C x)]
    calc
      _ = ∑ x ∈ T.erase i, if x = B j then a x else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [Pi.smul_apply,basis_entry C hs (hB hx),smul_eq_mul]
        split <;> simp
      _ = _ := by simp
  have hT : B j ≠ i := fun hh => hn (hh ▸ unit_mem B j)
  have hsum := congrFun ((sum_erase_add T (fun x => a x • C x) hi).trans he) j
  simp only [Pi.add_apply,hs',Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mem_erase,and_iff_right hT] at hsum
  by_cases h : B j ∈ T
  · rw [ite_eq_left h] at hsum
    exact iff_of_true (fun hz => ha _ h (by simpa [hz] using hsum)) h
  rw [ite_eq_right h,zero_add] at hsum
  simp [h,(mul_eq_zero.mp hsum).resolve_left (ha i hi)]

theorem local_support {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) {T : Finset ι} (ht : T ∈ edges C r)
    {i : ι} (hil : i ∈ light C B r) (hit : i ∈ T) (j : Fin k) : C i j ≠ 0 ↔ B j ∈ T :=
  basis_dep C hs.1 ((mem_edges C).mp ht).2 hit (mem_sdiff.mp hil).2 (single_parity C hs hc hp ht hil hit) j

theorem local_weight {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) {i : ι}
    (hil : i ∈ light C B r) : (nz (C i)).card = r := by
  obtain ⟨T,he,hit⟩ := (recover_edge C).mp
    ((mem_short C).mp (mem_sdiff.mp hil).1)
  have ht := (mem_edges C).mpr he
  have hsupp : (nz (C i)).image B = T.erase i := by
    ext v
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      refine mem_erase.mpr ⟨fun hh => (mem_sdiff.mp hil).2 (hh ▸ unit_mem B j),?_⟩
      exact (local_support C hs hc hp ht hil hit j).mp (mem_nz.mp hj)
    intro hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp (single_parity C hs hc hp ht hil hit hv)
    exact mem_image.mpr ⟨j,mem_nz.mpr ((local_support C hs hc hp ht hil hit j).mpr
      (mem_erase.mp hv).2),rfl⟩
  rw [← card_image_of_injective _ B.injective,hsupp,card_erase_of_mem hit,
    (edge_full C hc (sys_info C hs) hp.1 he).1]
  omega

theorem local_cover {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) (j : Fin k) :
    ∃! i, i ∈ light C B r ∧ C i j ≠ 0 := by
  obtain ⟨T,ht,hj⟩ := (recover_edge C).mp (hs.2 j)
  have hT := (mem_edges C).mpr ht
  obtain ⟨i,he⟩ := card_eq_one.mp (only_light C hs hc hp hT)
  have hh : i ∈ light C B r ∩ T := by simp [he]
  obtain ⟨hil,hit⟩ := mem_inter.mp hh
  refine ⟨i,⟨hil,(local_support C hs hc hp hT hil hit j).mpr hj⟩,?_⟩
  rintro v ⟨hl,hv⟩
  obtain ⟨U,hu,hvu⟩ := (recover_edge C).mp ((mem_short C).mp (mem_sdiff.mp hl).1)
  have hU := (mem_edges C).mpr hu
  have hj' := (local_support C hs hc hp hU hl hvu j).mp hv
  have het : T = U := by
    by_contra hn
    exact Finset.disjoint_left.mp (edge_disjoint C hc (sys_info C hs) hp.1 hT hU hn) hj hj'
  have hw : v ∈ light C B r ∩ T := mem_inter.mpr ⟨hl,het.symm ▸ hvu⟩
  rwa [he,mem_singleton] at hw

theorem weight_witness {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) (j : Fin k) :
    ∃ i ∈ light C B r, C i j ≠ 0 ∧
      nz (enc C (Pi.single j 1)) = {B j,i} ∪ (shortSet C r)ᶜ ∧
      (nz (enc C (Pi.single j 1))).card = d := by
  obtain ⟨i,⟨hl,hj⟩,hu⟩ := local_cover C hs hc hp j
  let W := nz (enc C (Pi.single j 1))
  have hsub : W ⊆ {B j,i} ∪ (shortSet C r)ᶜ := by
    intro v hv
    have h : C v j ≠ 0 := by
      simpa [enc,dotProduct_single] using mem_nz.mp hv
    by_cases hv' : v ∈ shortSet C r
    · apply mem_union_left
      by_cases hB : v ∈ units B
      · rw [basis_entry C hs.1 hB] at h
        exact mem_insert.mpr (Or.inl (by split at h <;> simp_all only [ne_eq,not_true_eq_false]))
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hu v ⟨mem_sdiff.mpr ⟨hv',hB⟩,h⟩)))
    exact mem_union_right _ (mem_compl.mpr hv')
  have hx : (Pi.single j 1 : Fin k → K) ≠ 0 := by
    intro hz
    have hh := congrFun hz j
    simp at hh
  have ha : d ≤ W.card := hc.2.2.2 _ hx
  have hb := card_union_le ({B j,i} : Finset ι) (shortSet C r)ᶜ
  have hne : B j ≠ i := fun he => (mem_sdiff.mp hl).2 (he ▸ unit_mem B j)
  obtain ⟨_,_,hd,hf⟩ := count_edges C hc (sys_info C hs) hp
  rw [card_pair hne,hf] at hb
  have hw := card_le_card hsub
  have heq : W = {B j,i} ∪ (shortSet C r)ᶜ := eq_of_subset_of_card_le hsub (by omega)
  refine ⟨i,hl,hj,heq,?_⟩
  change W.card = d
  omega

theorem dense {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι))
    {v : ι} (hv : v ∉ shortSet C r) : ∀ j, C v j ≠ 0 := by
  intro j
  obtain ⟨i,_,_,he,_⟩ := weight_witness C hs hc hp j
  have hh : v ∈ nz (enc C (Pi.single j 1)) :=
    he.symm ▸ mem_union_right _ (mem_compl.mpr hv)
  simpa [enc,dotProduct_single] using mem_nz.mp hh

def claim_10 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r : ℕ, isCode C d → exactDist C d →
    smallParams k r d (Fintype.card ι) → ∀ B, systematicInfo C B r →
  systematic C B ∧ ∃ L H : Finset ι, partition3 (units B) L H ∧
    L.card = k/r ∧ H.card + 2 = d ∧
    (∀ i ∈ L, (nz (C i)).card = r) ∧
    ((L : Set ι).PairwiseDisjoint fun i => nz (C i)) ∧
    (L.biUnion fun i => nz (C i)) = univ ∧
    ∀ i ∈ H, (nz (C i)).card = k

theorem prove_claim_10 : claim_10 := by
  intro K f fk ι fi di k C d r hc _ hp B hs
  obtain ⟨_,_,hd,hh⟩ := count_edges C hc (sys_info C hs) hp
  refine ⟨hs.1,light C B r,(shortSet C r)ᶜ,split3 C hs,light_card C hs hc hp,by omega,
    fun _ hl => local_weight C hs hc hp hl,?_,?_,?_⟩
  · intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro j hja hjb
    obtain ⟨i,_,hu⟩ := local_cover C hs hc hp j
    exact hne ((hu a ⟨ha,mem_nz.mp hja⟩).trans (hu b ⟨hb,mem_nz.mp hjb⟩).symm)
  · apply eq_univ_of_forall
    intro j
    obtain ⟨i,⟨hi,hj⟩,_⟩ := local_cover C hs hc hp j
    exact mem_biUnion.mpr ⟨i,hi,mem_nz.mpr hj⟩
  intro i hi
  have he : nz (C i) = univ := eq_univ_of_forall fun j => mem_nz.mpr (dense C hs hc hp
    (mem_compl.mp hi) j)
  rw [he,card_univ,Fintype.card_fin]

def claim_11 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r : ℕ, isCode C d → exactDist C d →
    smallParams k r d (Fintype.card ι) → ∀ B, systematicInfo C B r →
    ∃ L H, partition3 (units B) L H ∧ L.card = k/r ∧ H.card + 2 = d ∧
    (∀ i ∈ L, atCost C i r) ∧
    (∀ i ∈ H, ∃ s, atCost C i s ∧ (k : ℤ) - ((k/r : ℕ) - (1:ℤ))*(d-3:ℤ) ≤ (s:ℤ))

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem min_cost {i : ι} {m : ℕ} (h : recover C i m) :
    ∃ s, atCost C i s := by
  have hz : ∃ s, recover C i s := ⟨m,h⟩
  exact ⟨Nat.find hz,Nat.find_spec hz,fun _ hh => Nat.find_min' hz hh⟩

variable {U τ : Type} [AddCommGroup U] [Module K U] [Fintype U]

theorem kernel_count (f : U →ₗ[K] K) (hf : f ≠ 0) :
    (univ.filter fun x => f x = 0).card * Fintype.card K ≤ Fintype.card U := by
  let A := univ.filter fun x => f x = 0
  change A.card * Fintype.card K ≤ Fintype.card U
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  let e : A × K → U := fun p => p.1.val + p.2 • v
  have inj : Function.Injective e := by
    rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ h
    change x + a • v = y + b • v at h
    have he := congrArg f h
    simp only [map_add,map_smul,(mem_filter.mp hx).2,(mem_filter.mp hy).2,
      zero_add,smul_eq_mul] at he
    have ht := mul_right_cancel₀ hv he
    subst b
    have heq := add_right_cancel h
    subst y
    rfl
  simpa using Fintype.card_le_of_injective e inj

theorem avoid_zeros (D : Finset τ) (f : τ → U →ₗ[K] K) (hf : ∀ i ∈ D, f i ≠ 0)
    (hq : D.card < Fintype.card K) : ∃ u : U, ∀ i ∈ D, f i u ≠ 0 := by
  let bad := fun i => univ.filter fun x => f i x = 0
  by_contra! h
  have he : D.biUnion bad = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i,hi,hx⟩ := h x
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hu := Nat.mul_le_mul_right (Fintype.card K)
    (card_biUnion_le (s := D) (t := bad))
  rw [he,card_univ,sum_mul] at hu
  have hv : ∑ i ∈ D, (bad i).card * Fintype.card K ≤ ∑ _ ∈ D, Fintype.card U :=
    sum_le_sum fun i hi => kernel_count (f i) (hf i hi)
  rw [sum_const,smul_eq_mul,mul_comm] at hv
  exact (Nat.mul_lt_mul_of_pos_left hq Fintype.card_pos).not_ge (hu.trans hv)

noncomputable def orth (L : Submodule K (ι → K)) : Submodule K (ι → K) where
  carrier := {y | ∀ x ∈ L, x ⬝ᵥ y = 0}
  zero_mem' := fun _ _ => dotProduct_zero _
  add_mem' := fun {x y} hx hy v hv => by rw [dotProduct_add,hx v hv,hy v hv,zero_add]
  smul_mem' := fun a y hy v hv => by rw [dotProduct_smul,hy v hv,smul_zero]

omit [Fintype K] in
theorem orth_orth (L : Submodule K (ι → K)) {v : ι → K} :
    v ∈ L ↔ ∀ y ∈ orth L, v ⬝ᵥ y = 0 := by
  constructor
  · exact fun hv _ hy => hy _ hv
  intro h
  by_contra hn
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨x,rfl⟩ := (dotProductEquiv K ι).surjective f
  have he : x ∈ orth L := fun u hu => (dotProduct_comm u x).trans (hk hu)
  exact hf ((dotProduct_comm x v).trans (h x he))

def core (L : Submodule K (ι → K)) (S : Finset ι) : Prop :=
  ∀ a ∈ L, nz a ⊆ S → a = 0

def general (L : Submodule K (ι → K)) : Prop :=
  (∀ a ∈ L, (∑ i, a i • C i) = 0) ∧ ∀ S : Finset ι, S.card = k → core L S → rk C S = k

omit [Fintype K] [DecidableEq ι] in
theorem smaller_core {L : Submodule K (ι → K)} {S T : Finset ι} (h : S ⊆ T)
    (hc : core L T) : core L S := fun a ha hn => hc a ha (hn.trans h)

omit [Fintype K] in
theorem columns_relation {S : Finset ι} (h : k < S.card) :
    ∃ a : ι → K, a ≠ 0 ∧ nz a ⊆ S ∧ (∑ i, a i • C i) = 0 := by
  have hn : ¬ LinearIndependent K (fun i : S => C i) := by
    intro hh
    have hl := hh.fintype_card_le_finrank
    rw [Fintype.card_coe,finrank_pi,Fintype.card_fin] at hl
    omega
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let a : ι → K := fun j => if hj : j ∈ S then g ⟨j,hj⟩ else 0
  have he : nz a ⊆ S := by
    intro j hj
    by_contra hjs
    exact mem_nz.mp hj (by simp [a,hjs])
  refine ⟨a,fun hz => hi (by simpa [a] using congrFun hz i.val),he,?_⟩
  rw [← sum_subset (subset_univ S) (fun j _ hj => by simp [a,hj]),
    ← S.sum_attach (fun j => a j • C j)]
  change (∑ j : S, a j • C j) = 0
  simpa [a] using hg

omit [Fintype K] [DecidableEq ι] in
theorem prepend_rank {S : Finset ι} {y a : ι → K}
    (h : rk C S = k) (ha : nz a ⊆ S) (h0 : (∑ i, a i • C i) = 0)
    (hy : a ⬝ᵥ y ≠ 0) :
    rk (fun i => Fin.cons (y i) (C i) : ι → Fin (k+1) → K) S = k+1 := by
  let D : ι → Fin (k+1) → K := fun i => Fin.cons (y i) (C i)
  refine le_antisymm (rk_le D _) (le_of_not_gt fun hn => ?_)
  obtain ⟨x,hx,he⟩ := (rk_deficient D S).mp hn
  let z : Fin k → K := fun j => x j.succ
  have heq (i : ι) : enc D x i = y i * x 0 + enc C z i := by
    simp [enc,dotProduct,Fin.sum_univ_succ,D,z]
  have hsum : (a ⬝ᵥ y)*x 0 + (∑ i, a i • C i) ⬝ᵥ z = 0 := by
    rw [sum_dotProduct]
    conv_lhs => lhs; lhs; unfold dotProduct
    rw [sum_mul,← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    rw [smul_dotProduct,smul_eq_mul,mul_assoc,← mul_add]
    by_cases hi : i ∈ S
    · exact mul_eq_zero_of_right _ ((heq i).symm.trans (he i hi))
    have hi0 : a i = 0 := by_contra fun hne => hi (ha (mem_nz.mpr hne))
    rw [hi0,zero_mul]
  rw [h0,zero_dotProduct,add_zero] at hsum
  have hz := (mul_eq_zero.mp hsum).resolve_left hy
  have z0 : z = 0 := by
    by_contra hm
    have hl := (rk_deficient C S).mpr ⟨z,hm,fun i hi => by
      simpa [heq,hz] using he i hi⟩
    omega
  apply hx
  funext i
  cases i using Fin.cases with
  | zero => exact hz
  | succ j => exact congrFun z0 j

omit [Fintype K] [DecidableEq ι] in
theorem prepend_orth {L : Submodule K (ι → K)} {y : ι → K}
    (h : ∀ a ∈ L, (∑ i, a i • C i) = 0) (hy : y ∈ orth L) :
    ∀ a ∈ L, (∑ i, a i • (Fin.cons (y i) (C i) : Fin (k+1) → K)) = 0 := by
  intro a ha
  funext j
  rw [Finset.sum_apply j univ (fun i => a i • (Fin.cons (y i) (C i) : Fin (k+1) → K))]
  cases j using Fin.cases with
  | zero =>
    simp only [Pi.smul_apply,Fin.cons_zero,smul_eq_mul]
    exact hy a ha
  | succ j =>
    simpa only [Pi.smul_apply,Fin.cons_succ,Finset.sum_apply,Pi.zero_apply] using congrFun (h a ha) j

theorem generic_aux (L : Submodule K (ι → K)) (D : Finset (Finset ι))
    (hh : ∀ S ∈ D, core L S) (hq : D.card < Fintype.card K)
    (m : ℕ) (hc : ∀ S ∈ D, m ≤ S.card) :
    ∃ F : ι → Fin m → K, (∀ a ∈ L, (∑ i, a i • F i) = 0) ∧ ∀ S ∈ D, rk F S = m := by
  induction m with
  | zero =>
    refine ⟨0,fun _ _ => by simp,fun S _ => Nat.eq_zero_of_le_zero (rk_le (K := K) (k := 0) (0 : ι → Fin 0 → K) S)⟩
  | succ m ih =>
    obtain ⟨F,hF,hS⟩ := ih fun S h => Nat.le_of_succ_le (hc S h)
    have ex (S : Finset ι) (hs : S ∈ D) := columns_relation F (hc S hs)
    choose! a ha hn hz using ex
    let f := fun S => (dotProductEquiv K ι (a S)).comp (orth L).subtype
    have hf (S) (hs : S ∈ D) : f S ≠ 0 := by
      intro h
      apply ha S hs
      apply hh S hs _ _ (hn S hs)
      apply (orth_orth L).mpr
      intro y hy
      exact LinearMap.congr_fun h ⟨y,hy⟩
    obtain ⟨y,hy⟩ := avoid_zeros D f hf hq
    exact ⟨fun i => Fin.cons (y.val i) (F i),prepend_orth F hF y.property,
      fun S hs => prepend_rank F (hS S hs) (hn S hs) (hz S hs) (hy S hs)⟩

theorem generic_exists (L : Submodule K (ι → K)) (k : ℕ)
    (hq : (Fintype.card ι)^k < Fintype.card K) :
    ∃ C : ι → Fin k → K, general C L := by
  let D := (univ.powersetCard k).filter (core L)
  have hc : D.card < Fintype.card K := by
    refine lt_of_le_of_lt (card_filter_le _ _) ?_
    rw [card_powersetCard,card_univ]
    exact (Nat.choose_le_pow _ _).trans_lt hq
  obtain ⟨F,hF,hS⟩ := generic_aux L D (fun _ h => (mem_filter.mp h).2) hc k
    (fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2.ge)
  exact ⟨F,hF,fun S hs h => hS S (mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,hs⟩,h⟩)⟩

def claim_13 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Submodule K (ι → K)) (k : ℕ), 0 < k → k*(Fintype.card ι)^k < Fintype.card K →
    ∃ C : ι → Fin k → K, general C L

theorem prove_claim_13 : claim_13 := by
  intro K f fk ι fi di L k hk hq
  exact generic_exists L k (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hk) hq)

omit [Fintype K] [DecidableEq ι] in
theorem full_if_core {L : Submodule K (ι → K)} (h : general C L) {S : Finset ι}
    (hc : core L S) (hl : k ≤ S.card) : rk C S = k := by
  obtain ⟨T,ht,hk⟩ := exists_subset_card_eq hl
  exact le_antisymm (rk_le C _) ((h.2 T hk (smaller_core ht hc)).symm.trans_le (rk_mono C ht))

omit [Fintype K] [DecidableEq ι] in
theorem general_dist {L : Submodule K (ι → K)} (h : general C L) {d : ℕ}
    (hh : ∀ S : Finset ι, S.card + d > Fintype.card ι → ∃ T ⊆ S, core L T ∧ k ≤ T.card) :
    distAtLeast C d := by
  intro x hx
  by_contra! hon
  let W := univ.filter fun i => enc C x i = 0
  have he : (nz (enc C x)).card + W.card = Fintype.card ι := by
    simpa [nz,W,Nat.add_comm] using card_filter_add_card_filter_not
      (s := univ) (fun i => enc C x i = 0)
  obtain ⟨T,ht,hL,hk⟩ := hh W (by omega)
  have hl := (rk_deficient C T).mpr ⟨x,hx,fun _ hi => (mem_filter.mp (ht hi)).2⟩
  exact hl.ne (full_if_core C h hL hk)

omit [Fintype K] [DecidableEq ι] in
theorem gen_dep {L : Submodule K (ι → K)} (h : general C L) {a : ι → K}
    (ha : a ∈ L) (hn : a ≠ 0) :
    dep C (nz a) := (dep_dual C).mpr ⟨a,hn,(dot_check C a).mpr (h.1 a ha),rfl⟩

omit [Fintype K] in
theorem gen_recover {L : Submodule K (ι → K)} (h : general C L) {a : ι → K}
    (ha : a ∈ L) {i : ι} (hi : i ∈ nz a) {r : ℕ} (hr : (nz a).card ≤ r+1) :
    recover C i r := by
  have hn : a ≠ 0 := fun h0 => mem_nz.mp hi (congrFun h0 i)
  exact (recover_edge C).mpr ⟨nz a,⟨hr,gen_dep C h ha hn⟩,hi⟩

omit [Fintype K] in
theorem full_of_dist {d : ℕ} (hd : 0 < d) (h : distAtLeast C d) :
    rk C univ = k := by
  refine le_antisymm (rk_le C _) (le_of_not_gt fun he => ?_)
  have hh := (distance_iff C d).mp h _ he
  rw [card_univ] at hh
  omega

def printCore (L : Submodule K (ι → K)) (S : Finset ι) : Prop :=
  ∀ a ∈ L, ¬ nz a ⊆ S

omit [Fintype K] [DecidableEq ι] in
theorem no_printed (L : Submodule K (ι → K)) (S : Finset ι) : ¬ printCore L S := by
  intro h
  exact h 0 L.zero_mem (by rw [nz_empty.mpr rfl];exact empty_subset _)

variable {t r g : ℕ}

noncomputable def whole (P : Fin t → Finset ι) (S : Finset ι) :=
  univ.filter fun i => P i ⊆ S

def packets (P : Fin t → Finset ι) (r : ℕ) : Prop :=
  (∀ i, (P i).card = r+1) ∧ Pairwise fun i j => Disjoint (P i) (P j)

omit [Fintype ι] in
theorem whole_mem {P : Fin t → Finset ι} {S : Finset ι} {i : Fin t} :
    i ∈ whole P S ↔ P i ⊆ S := by simp [whole]

omit [Fintype ι] in
theorem packet_count {P : Fin t → Finset ι} (hp : packets P r) (A : Finset (Fin t)) :
    (A.biUnion P).card = A.card*(r+1) := by
  rw [card_biUnion (show (A : Set (Fin t)).PairwiseDisjoint P from
    fun _ _ _ _ h => hp.2 h)]
  simp [hp.1]

omit [Fintype ι] in
theorem packet_le {P : Fin t → Finset ι} (hp : packets P r) (S : Finset ι) :
    (whole P S).card*(r+1) ≤ S.card := by
  rw [← packet_count hp]
  exact card_le_card (biUnion_subset.mpr fun _ hi => whole_mem.mp hi)

omit [Fintype ι] in
theorem prune (P : Fin t → Finset ι) (hp : packets P r) (S : Finset ι) :
    ∃ U ⊆ S, S.card ≤ U.card + (whole P S).card ∧ ∀ i, ¬ P i ⊆ U := by
  have hh (i) : (P i).Nonempty := card_pos.mp (by rw [hp.1];omega)
  choose f hf using hh
  let B := (whole P S).image f
  have hB : B ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact whole_mem.mp hi (hf _)
  refine ⟨S \ B,sdiff_subset,?_,?_⟩
  · have := card_sdiff_add_card_eq_card hB
    have hb : B.card ≤ (whole P S).card := card_image_le
    omega
  · intro i h
    have hi := whole_mem.mpr (show P i ⊆ S from h.trans sdiff_subset)
    exact (mem_sdiff.mp (h (hf i))).2 (mem_image.mpr ⟨i,hi,rfl⟩)

omit [Fintype K] in
theorem cover_large_core {L : Submodule K (ι → K)} (h : general C L)
    {P : Fin t → Finset ι} (hp : packets P r)
    (h0 : ∀ S : Finset ι, (∀ i, ¬ P i ⊆ S) → core L S)
    (S : Finset ι) (hs : rk C S < k) :
    S.card < k + (whole P S).card ∧ (whole P S).card*r < k := by
  obtain ⟨U,hu,hc,hh⟩ := prune P hp S
  have hU : U.card < k := by
    by_contra! hv
    exact hs.not_ge ((full_if_core C h (h0 U hh) hv).symm.trans_le (rk_mono C hu))
  have hm := packet_le hp S
  rw [Nat.mul_add,mul_one] at hm
  constructor <;> omega

abbrev Grid (t r : ℕ) := Fin t × Fin (r+1)

def slab (r : ℕ) (i : Fin t) : Finset (Grid t r) := {i} ×ˢ univ

theorem in_slab {x : Grid t r} {i : Fin t} : x ∈ slab r i ↔ x.1 = i := by rw [slab,mem_product];simp

theorem slab_packets (t r : ℕ) : packets (slab (t := t) r) r := by
  refine ⟨fun i => by simp [slab],?_⟩
  intro i j h
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    h ((in_slab.mp hi).symm.trans (in_slab.mp hj))

def repSpace (K : Type) [Field K] (t r : ℕ) : Submodule K (Grid t r → K) where
  carrier := {x | ∀ i a b, x (i,a) = x (i,b)}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {x y} hx hy i a b => by rw [Pi.add_apply,Pi.add_apply,hx i a b,hy i a b]
  smul_mem' := fun c x hx i a b => by rw [Pi.smul_apply,Pi.smul_apply,hx i a b]

def packCheck (r : ℕ) (i : Fin t) (x : Grid t r) : K := if x.1 = i then 1 else 0

omit [Fintype K] in
theorem packCheck_mem (r : ℕ) (i : Fin t) :
    packCheck (K := K) r i ∈ repSpace K t r := fun _ _ _ => rfl

omit [Fintype K] in
theorem packCheck_support (r : ℕ) (i : Fin t) :
    nz (packCheck (K := K) r i) = slab r i := by
  ext x
  simp [mem_nz,packCheck,in_slab]

omit [Fintype K] in
theorem rep_core (S : Finset (Grid t r)) :
    core (repSpace K t r) S ↔ ∀ i : Fin t, ¬ slab r i ⊆ S := by
  constructor
  · intro h i hh
    have e := h _ (packCheck_mem r i) (by rwa [packCheck_support])
    have h0 := congrFun e (i,0)
    simp [packCheck] at h0
  · intro h a ha hn
    ext x
    rcases x with ⟨i,j⟩
    by_contra he
    apply h i
    rintro ⟨w,z⟩ hw
    have heq : w = i := in_slab.mp hw
    subst w
    exact hn (mem_nz.mpr (by rwa [ha i z j]))

omit [Fintype K] in
theorem tight_dist {r d : ℕ} (hc : isCode C d) (hi : info C r)
    (hr : 0 < r) (he : optimalLen (Fintype.card ι) k r d) : exactDist C d := by
  refine ⟨hc.2.2.2,?_⟩
  by_contra! hh
  have hf : isCode C (d+1) := by
    refine ⟨hc.1,Nat.succ_pos _,hc.2.2.1,?_⟩
    intro x hx
    have hl := hc.2.2.2 x hx
    exact Nat.lt_of_le_of_ne hl (hh x hx).symm
  have := lower_r C hf hr hi
  unfold optimalLen at he
  omega

def claim_14 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (t r k : ℕ) (F : Grid t r → Fin k → K),
    0 < k → 0 < r → general F (repSpace K t r) →
    ∀ S : Finset (Grid t r), rk F S < k →
    let b := (whole (slab r) S).card
    S.card < k+b ∧ b*r < k ∧ S.card + 1 ≤ k+(k-1)/r ∧ (k-1)/r + 1 = k ⌈/⌉ r

theorem prove_claim_14 : claim_14 := by
  intro K f fk t r k F hk hr h S hs b
  obtain ⟨ha,hb⟩ := cover_large_core F h (slab_packets t r) (fun W => (rep_core W).mpr) S hs
  have hle : b ≤ (k-1)/r := (Nat.le_div_iff_mul_le hr).mpr (Nat.le_pred_of_lt hb)
  have he := ceil_succ (a := k-1) hr
  rw [Nat.sub_add_cancel hk] at he
  exact ⟨ha,hb, (show S.card+1 ≤ k+b from ha).trans (Nat.add_le_add_left hle k),he.symm⟩

def claim_15 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n k r d : ℕ), 0 < n → 0 < k → 0 < r → 2 ≤ d →
    k*n^k < Fintype.card K → r+1 ∣ n → optimalLen n k r d →
    let J := Grid (n/(r+1)) r
    Fintype.card J = n ∧ ∃ C : J → Fin k → K,
      isCode C d ∧ exactDist C d ∧ every C r

theorem prove_claim_15 : claim_15 := by
  intro K f fk n k r d hn hk hr hd hq hv he J
  have hj : Fintype.card J = n := by
    unfold J Grid
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.div_mul_cancel hv]
  obtain ⟨F,hF⟩ := prove_claim_13 K J (repSpace K _ _) k hk (by rw [hj];exact hq)
  have hall : every F r := by
    rintro ⟨i,j⟩
    exact gen_recover F hF (packCheck_mem r i) (by
      rw [packCheck_support,in_slab]) (by
      rw [packCheck_support,(slab_packets _ _).1])
  have hd' : distAtLeast F d := by
    rw [distance_iff]
    intro S hs
    obtain ⟨_,_,ha,hb⟩ := prove_claim_14 K _ _ k F hk hr hF S hs
    unfold optimalLen at he
    omega
  have hc : isCode F d := ⟨hk,by omega,full_of_dist F (by omega) hd',hd'⟩
  exact ⟨hj,F,hc,tight_dist F hc (all_info F hall hc.2.2.1) hr (by rw [hj];exact he),hall⟩

abbrev Slots (t r g : ℕ) := Grid t r ⊕ Fin g

def packet (r g : ℕ) (i : Fin t) : Finset (Slots t r g) :=
  (slab r i).map Function.Embedding.inl

def globalSlots (t r g : ℕ) : Finset (Slots t r g) :=
  univ.map Function.Embedding.inr

def leftSlots (t r g : ℕ) : Finset (Slots t r g) :=
  univ.map Function.Embedding.inl

def marked (t g : ℕ) (A : Finset (Fin (r+1))) : Finset (Slots t r g) :=
  (univ ×ˢ A).map Function.Embedding.inl ∪ globalSlots t r g

theorem slots_card (t r g : ℕ) : Fintype.card (Slots t r g) = t*r+t+g := by
  simp [Slots,Grid,Nat.mul_add]

theorem packet_left {i j : Fin t} {x : Fin (r+1)} :
    Sum.inl (i,x) ∈ packet r g j ↔ i = j := by simp [packet,in_slab]

theorem packet_right {j : Fin t} {x : Fin g} : Sum.inr x ∉ packet r g j := by
  simp [packet]

theorem packet_family (t r g : ℕ) : packets (packet (t := t) r g) r := by
  refine ⟨fun i => by rw [packet,card_map,(slab_packets t r).1],?_⟩
  intro i j hn
  apply Finset.disjoint_left.mpr
  rintro (⟨a,b⟩|x) ha hb
  · exact hn ((packet_left.mp ha).symm.trans (packet_left.mp hb))
  exact packet_right ha

theorem left_card (t r g : ℕ) : (leftSlots t r g).card = t*r+t := by
  simp [leftSlots,Grid,Nat.mul_add]

theorem global_card (t r g : ℕ) : (globalSlots t r g).card = g := by
  simp [globalSlots]

theorem slots_compl (t r g : ℕ) : (leftSlots t r g)ᶜ = globalSlots t r g := by
  ext i
  cases i <;> simp [leftSlots,globalSlots]

theorem packet_subset (r g : ℕ) (i : Fin t) : packet r g i ⊆ leftSlots t r g :=
  map_subset_map.mpr (subset_univ _)

theorem all_packets (t r g : ℕ) : (univ.biUnion (packet (t := t) r g)) = leftSlots t r g := by
  apply eq_of_subset_of_card_le (biUnion_subset.mpr (fun _ _ => packet_subset _ _ _))
  rw [packet_count (packet_family t r g),left_card,card_univ,Fintype.card_fin,Nat.mul_add,mul_one]

theorem marked_left {i : Fin t} {x : Fin (r+1)} {A : Finset (Fin (r+1))} :
    Sum.inl (i,x) ∈ marked t g A ↔ x ∈ A := by
  simp [marked,globalSlots]

theorem marked_right {x : Fin g} {A : Finset (Fin (r+1))} :
    Sum.inr x ∈ marked t g A := by simp [marked,globalSlots]

theorem marked_card (t g : ℕ) (A : Finset (Fin (r+1))) :
    (marked t g A).card = t*A.card+g := by
  have hd : Disjoint ((univ ×ˢ A).map Function.Embedding.inl) (globalSlots t r g) := by
    apply Finset.disjoint_left.mpr
    rintro (x|x) ha hb
    · simp [globalSlots] at hb
    simp at ha
  rw [marked,card_union_of_disjoint hd,card_map,card_product,global_card,
    card_univ,Fintype.card_fin]

theorem pack_marked_card (g : ℕ) (i : Fin t) (A : Finset (Fin (r+1))) :
    (packet r g i ∩ marked t g A).card = A.card := by
  have he : packet r g i ∩ marked t g A = (A.map
      ((Function.Embedding.sectR i (Fin (r+1))).trans (Function.Embedding.inl (β := Fin g)))) := by
    ext v
    rcases v with ⟨j,x⟩|x
    · rw [mem_inter,packet_left,marked_left,mem_map]
      constructor
      · rintro ⟨rfl,hx⟩
        exact ⟨x,hx,rfl⟩
      · rintro ⟨y,hy,h⟩
        change Sum.inl (i,y) = (Sum.inl (j,x) : Slots t r g) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
        exact ⟨rfl,hy⟩
    simp [packet_right]
  rw [he,card_map]

def checkL (A : Finset (Fin (r+1))) (w : Fin (r+1) → K) (t g : ℕ) :
    Submodule K (Slots t r g → K) where
  carrier := {z | ∃ (c : K) (b : Fin t → K),
    (∀ i x, z (.inl (i,x)) = (if x ∈ A then c else 0) + b i * w x) ∧
    (∀ x, z (.inr x) = c)}
  zero_mem' := ⟨0,0,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨c,b,hx,hx'⟩ ⟨d,a,hy,hy'⟩
    refine ⟨c+d,b+a,?_,fun i => by rw [Pi.add_apply,hx',hy']⟩
    intro i z
    rw [Pi.add_apply,hx,hy,Pi.add_apply]
    split <;> ring
  smul_mem' := by
    rintro u z ⟨c,b,h,h'⟩
    refine ⟨u*c,u • b,?_,fun x => by rw [Pi.smul_apply,h',smul_eq_mul]⟩
    intro i x
    rw [Pi.smul_apply,h,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    split <;> ring

def packetWord (w : Fin (r+1) → K) (g : ℕ) (i : Fin t) : Slots t r g → K
  | .inl (j,x) => if j = i then w x else 0
  | .inr _ => 0

def markWord (K : Type) [Field K] (t g : ℕ) (A : Finset (Fin (r+1))) : Slots t r g → K
  | .inl (_,x) => if x ∈ A then 1 else 0
  | .inr _ => 1

omit [Fintype K] in
theorem packetWord_mem (A : Finset (Fin (r+1))) (w : Fin (r+1) → K) (g : ℕ) (i : Fin t) :
    packetWord w g i ∈ checkL A w t g := by
  refine ⟨0,Pi.single i 1,?_,fun _ => rfl⟩
  intro j x
  simp [packetWord,Pi.single_apply,ite_mul]

omit [Fintype K] in
theorem markWord_mem (A : Finset (Fin (r+1))) (w : Fin (r+1) → K) (t g : ℕ) :
    markWord K t g A ∈ checkL A w t g := by
  refine ⟨1,0,?_,fun _ => rfl⟩
  intro i x
  simp [markWord]

omit [Fintype K] in
theorem packetWord_nz {w : Fin (r+1) → K} (hw : ∀ j, w j ≠ 0) (g : ℕ) (i : Fin t) :
    nz (packetWord w g i) = packet r g i := by
  ext z
  rcases z with ⟨j,x⟩|x
  · simp [packetWord,mem_nz,packet_left,hw]
  simp [packetWord,mem_nz,packet_right]

omit [Fintype K] in
theorem markWord_nz (A : Finset (Fin (r+1))) (t g : ℕ) :
    nz (markWord K t g A) = marked t g A := by
  ext z
  rcases z with ⟨j,x⟩|x
  · simp [markWord,mem_nz,marked_left]
  simp [markWord,mem_nz,marked_right]

def marksOK (A : Finset (Fin (r+1))) (w : Fin (r+1) → K) (g : ℕ) : Prop :=
  0 < g ∧ A.card + g = r+1 ∧ (∀ j, w j ≠ 0) ∧ Function.Injective w

omit [Fintype K] in
theorem mark_cancellations {A : Finset (Fin (r+1))} {w : Fin (r+1) → K}
    (hw : marksOK A w g) {c b : K} (_hc : c ≠ 0) (hb : b ≠ 0) (i : Fin t)
    {z : Slots t r g → K} (hz : ∀ x, z (.inl (i,x)) = (if x ∈ A then c else 0) + b * w x) :
    (packet r g i \ nz z) ⊆ marked t g A ∧ (packet r g i \ nz z).card ≤ 1 := by
  have valid {x} (hx : x ∈ packet r g i \ nz z) :
      ∃ a ∈ A, x = Sum.inl (i,a) ∧ c + b*w a = 0 := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    rcases x with ⟨j,a⟩|a
    · have he := packet_left.mp h1
      subst j
      rw [mem_nz,not_ne_iff,hz a] at h2
      split at h2
      · exact ⟨a,by assumption,rfl,h2⟩
      rw [zero_add] at h2
      exact (mul_ne_zero hb (hw.2.2.1 a) h2).elim
    exact (packet_right h1).elim
  constructor
  · intro x hx
    obtain ⟨a,ha,rfl,_⟩ := valid hx
    exact marked_left.mpr ha
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨a,_,rfl,ha⟩ := valid hx
  obtain ⟨u,_,rfl,hu⟩ := valid hy
  have := hw.2.2.2 (mul_left_cancel₀ hb (add_left_cancel (ha.trans hu.symm)))
  rw [this]

omit [Fintype K] in
theorem mark_zeros {A : Finset (Fin (r+1))} {w : Fin (r+1) → K}
    (hw : marksOK A w g) {c b : K} (hc : c ≠ 0) (i : Fin t)
    {z : Slots t r g → K} (hz : ∀ x, z (.inl (i,x)) = (if x ∈ A then c else 0) + b*w x) :
    (packet r g i \ nz z).card ≤ g := by
  by_cases hb : b = 0
  · have hs : packet r g i ∩ marked t g A ⊆ nz z := by
      rintro (⟨j,x⟩|x) hh
      · obtain ⟨h1,h2⟩ := mem_inter.mp hh
        have he := packet_left.mp h1
        subst j
        rw [mem_nz,hz,ite_eq_left (marked_left.mp h2),hb,zero_mul,add_zero]
        exact hc
      exact (packet_right (mem_inter.mp hh).1).elim
    have h := card_le_card (show packet r g i ∩ marked t g A ⊆ packet r g i ∩ nz z from
      fun _ hm => mem_inter.mpr ⟨(mem_inter.mp hm).1,hs hm⟩)
    rw [pack_marked_card] at h
    have hh := card_inter_add_card_sdiff (packet r g i) (nz z)
    rw [(packet_family t r g).1] at hh
    have := hw.2.1
    omega
  exact (mark_cancellations hw hc hb i hz).2.trans hw.1

omit [Fintype K] in
theorem safe_core {A : Finset (Fin (r+1))} {w : Fin (r+1) → K} (hw : marksOK A w g)
    (S : Finset (Slots t r g)) (ha : ∀ i, ¬packet r g i ⊆ S)
    (hb : ¬globalSlots t r g ⊆ S ∨ ∃ i : Fin t, g < (packet r g i \ S).card) :
    core (checkL A w t g) S := by
  rintro z ⟨c,b,he,hM⟩ hn
  have hc : c = 0 := by
    by_contra hc
    rcases hb with hh|⟨i,hi⟩
    · apply hh
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      exact hn (mem_nz.mpr (by change z (.inr a) ≠ 0; rw [hM]; exact hc))
    have hle : packet r g i \ S ⊆ packet r g i \ nz z := sdiff_subset_sdiff (Subset.rfl) hn
    exact hi.not_ge ((card_le_card hle).trans (mark_zeros hw hc i (he i)))
  have hzero (i : Fin t) : b i = 0 := by
    by_contra h
    apply ha i
    rintro (⟨j,x⟩|x) hx
    · have hij := packet_left.mp hx
      subst j
      exact hn (mem_nz.mpr (by simp [he,hc,h,hw.2.2.1]))
    exact (packet_right hx).elim
  funext x
  cases x with
  | inl a => simp [he,hc,hzero]
  | inr a => exact (hM a).trans hc

theorem single_hole {S : Finset (Slots t r g)} (hs : S.card+1 = t*r+t)
    (hM : globalSlots t r g ⊆ S) (hb : (whole (packet r g) S).card + 1 = t) :
    ∃ i : Fin t, (packet r g i \ S).card = g+1 ∧ (packet r g i ∩ S).card + g = r := by
  let D := (whole (packet r g) S)ᶜ
  have hd : D.card = 1 := by
    rw [show D = _ from rfl,card_compl,Fintype.card_fin]
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hd
  have he : packet r g i \ S = Sᶜ := by
    apply Subset.antisymm (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)
    rintro (⟨j,x⟩|x) hx
    · have hm := mem_compl.mp hx
      have hj : j ∈ D := mem_compl.mpr fun hh => hm (whole_mem.mp hh (packet_left.mpr rfl))
      rw [hi,mem_singleton] at hj
      exact mem_sdiff.mpr ⟨packet_left.mpr hj,hm⟩
    exact (mem_compl.mp hx (hM (by simp [globalSlots]))).elim
  have h : (packet r g i \ S).card = g+1 := by
    rw [he,card_compl,slots_card]
    omega
  have e := card_inter_add_card_sdiff (packet r g i) S
  rw [(packet_family t r g).1] at e
  exact ⟨i,h,by omega⟩

omit [Fintype K] in
theorem mark_large {A : Finset (Fin (r+1))} {w : Fin (r+1) → K} (hw : marksOK A w g)
    (S : Finset (Slots t r g)) (hs : S.card+1 = t*r+t) :
    ∃ U ⊆ S, core (checkL A w t g) U ∧ t*r ≤ U.card := by
  have hp := packet_family t r g
  obtain ⟨U,hu,hc,hp'⟩ := prune _ hp S
  have hb : (whole (packet r g) S).card < t := by
    by_contra! h
    have hle := (Nat.mul_le_mul_right (r+1) h).trans (packet_le hp S)
    rw [Nat.mul_add,mul_one] at hle
    omega
  by_cases hm : globalSlots t r g ⊆ S
  · by_cases hb' : (whole (packet r g) S).card + 1 = t
    · obtain ⟨i,hi,_⟩ := single_hole hs hm hb'
      exact ⟨U,hu,safe_core hw U hp' (.inr ⟨i,lt_of_lt_of_le (by omega : g < (packet r g i \ S).card)
        (card_le_card (sdiff_subset_sdiff Subset.rfl hu))⟩),by omega⟩
    let a : Slots t r g := Sum.inr ⟨0,hw.1⟩
    have he := erase_subset a U
    refine ⟨U.erase a,he.trans hu,safe_core hw _ (fun i hh => hp' i (hh.trans he))
      (.inl (fun h => notMem_erase a U (h (by simp [a,globalSlots])))),?_⟩
    exact le_trans (by omega : t*r ≤ U.card-1) pred_card_le_card_erase
  exact ⟨U,hu,safe_core hw _ hp' (.inl fun h => hm (h.trans hu)),by omega⟩

omit [Fintype K] in
theorem mark_dist {A : Finset (Fin (r+1))} {w : Fin (r+1) → K} (hw : marksOK A w g)
    (F : Slots t r g → Fin (t*r) → K) (h : general F (checkL A w t g)) (ht : 0 < t) :
    distAtLeast F (g+2) := by
  apply general_dist F h
  intro S hs
  rw [slots_card] at hs
  obtain ⟨S',hs',hc⟩ := exists_subset_card_eq (show t*r+t-1 ≤ S.card by omega)
  obtain ⟨U,hu,ha,hb⟩ := mark_large hw S' (by omega)
  exact ⟨U,hu.trans hs',ha,hb⟩

omit [Fintype K] [DecidableEq ι] in
theorem change_general {L : Submodule K (ι → K)} (h : general C L)
    (φ : (Fin k → K) ≃ₗ[K] (Fin k → K)) : general (φ ∘ C) L := by
  constructor
  · intro a ha
    have he := congrArg φ (h.1 a ha)
    simpa only [map_sum,map_smul,map_zero,Function.comp_apply] using he
  intro S hs hc
  have hr := φ.finrank_map_eq (space C S)
  rw [space,Submodule.map_span,Set.image_image] at hr
  exact hr.trans (h.2 S hs hc)

omit [Fintype K] [Fintype ι] in
theorem standard_basis (I : Finset ι) (hi : I.card = k) (hr : rk C I = k) :
    ∃ (φ : (Fin k → K) ≃ₗ[K] (Fin k → K)) (B : Fin k ↪ ι),
    systematic (φ ∘ C) B ∧ units B = I := by
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin k) = Fintype.card I by
    rw [Fintype.card_fin,Fintype.card_coe,hi])
  let B : Fin k ↪ ι := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ I))
  have hu : units B = I := by
    ext i
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact (e j).property
    intro hx
    exact mem_image.mpr ⟨e.symm ⟨i,hx⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hs : ⊤ ≤ Submodule.span K (Set.range (C ∘ B)) := by
    have hh := hr
    have he : space C I = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [finrank_pi,Fintype.card_fin];exact hh)
    rw [← hu,space,units,coe_image,coe_univ,Set.image_univ,← Set.range_comp] at he
    exact he.ge
  have hl := linearIndependent_of_top_le_span_of_card_eq_finrank hs (finrank_pi _).symm
  let b := Module.Basis.mk hl hs
  refine ⟨b.equivFun,B,?_,hu⟩
  intro j
  have he : b j = C (B j) := Module.Basis.mk_apply hl hs j
  funext a
  rw [Function.comp_apply,← he,b.equivFun_self,Pi.single_apply]
  simp only [show a = j ↔ j = a from eq_comm]

omit [Fintype K] in
theorem standardize {L : Submodule K (ι → K)} (h : general C L)
    (I : Finset ι) (hi : I.card = k) (hc : core L I) :
    ∃ (D : ι → Fin k → K) (B : Fin k ↪ ι), general D L ∧ systematic D B ∧ units B = I := by
  obtain ⟨φ,B,hs,hu⟩ := standard_basis C I hi (h.2 I hi hc)
  exact ⟨φ ∘ C,B,change_general C h φ,hs,hu⟩

theorem choose_marks (r g : ℕ) (hg : 0 < g) (hle : g ≤ r) (hq : r+1 < Fintype.card K) :
    ∃ (A : Finset (Fin (r+1))) (w : Fin (r+1) → K), marksOK A w g := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (show r+1-g ≤ (univ : Finset (Fin (r+1))).card by
    simp)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (r+1)) ≤ Fintype.card Kˣ by
      rw [Fintype.card_fin,Fintype.card_units];omega)
  exact ⟨A,fun i => (f i).val,hg,by omega,fun i => (f i).ne_zero,
    fun i j hh => f.injective (Units.ext hh)⟩

omit [Fintype K] in
theorem mark_size {A : Finset (Fin (r+1))} {w : Fin (r+1) → K} (hw : marksOK A w g)
    (ht : 1 ≤ t) (hr : 0 < r) :
    (marked t g A).card = parityFloor (t*r) r (g+2)+1 := by
  rw [marked_card,parityFloor,Nat.mul_div_cancel _ hr]
  have hg := hw.1
  have ha := hw.2.1
  have hm : r = A.card + (g-1) := by omega
  have hh : t*r = t*A.card + ((t-1)*(g-1) + (g-1)) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel ht,← Nat.mul_add]
    exact congrArg (t*·) hm
  rw [show g+2-3=g-1 by omega,hh]
  omega

omit [Fintype K] in
theorem mark_basis {A : Finset (Fin (r+1))} {w : Fin (r+1) → K} (hw : marksOK A w g)
    (t : ℕ) :
    ∃ I ⊆ leftSlots t r g, I.card = t*r ∧ core (checkL A w t g) I := by
  obtain ⟨U,hu,hc,h⟩ := prune _ (packet_family t r g) (leftSlots t r g)
  have hb := card_le_univ (whole (packet r g) (leftSlots t r g))
  rw [Fintype.card_fin] at hb
  rw [left_card] at hc
  obtain ⟨I,hi,he⟩ := exists_subset_card_eq (show t*r ≤ U.card by omega)
  refine ⟨I,hi.trans hu,he,safe_core hw _ (fun i h' => h i (h'.trans hi)) (.inl ?_)⟩
  intro hall
  let a : Fin g := ⟨0,hw.1⟩
  have hh := hu (hi (hall (show Sum.inr a ∈ globalSlots t r g by simp [globalSlots])))
  simp [leftSlots] at hh

omit [Fintype K] in
theorem marked_short {A : Finset (Fin (r+1))} {w : Fin (r+1) → K} (hw : marksOK A w g)
    (F : Slots t r g → Fin k → K) (h : general F (checkL A w t g)) :
    leftSlots t r g ⊆ shortSet F r := by
  intro v hv
  obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_map.mp hv
  apply (mem_short F).mpr
  apply gen_recover F h (packetWord_mem A w g i)
  · rw [packetWord_nz hw.2.2.1]
    exact packet_left.mpr rfl
  rw [packetWord_nz hw.2.2.1,(packet_family t r g).1]

def realizes (K : Type) [Field K] (n k r d u : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = n ∧
    ∃ (F : J → Fin k → K) (B : Fin k ↪ J) (L H : Finset J),
      isCode F d ∧ exactDist F d ∧ systematicInfo F B r ∧
      partition3 (units B) L H ∧ L.card = k/r ∧ H.card = d-2 ∧
      (∀ i ∈ L, atCost F i r) ∧ ∀ i ∈ H, atCost F i u

theorem attain_short {d r : ℕ} {B : Fin k ↪ ι}
    (hp : smallParams k r d (Fintype.card ι))
    (hd : distAtLeast C d) (hs : systematicInfo C B r)
    (he : ∀ i ∈ (shortSet C r)ᶜ, recover C i (parityFloor k r d))
    (hpos : 0 < d) :
    realizes K (Fintype.card ι) k r d (parityFloor k r d) := by
  obtain ⟨hr,hv,hl,hN⟩ := hp.1
  have hc : isCode C d := ⟨by omega,hpos,full_of_dist C hpos hd,hd⟩
  have hi := sys_info C hs
  have ha := tight_dist C hc hi hr (by unfold optimalLen;rw [ceil_eq_of_dvd hr hv];exact hN)
  refine ⟨ι,inferInstance,inferInstance,rfl,C,B,light C B r,(shortSet C r)ᶜ,
    hc,ha,hs,split3 C hs,light_card C hs hc hp,(count_edges C hc hi hp).2.2.2,
    fun i h => cost_low C hc hi hp.1 (mem_sdiff.mp h).1,?_⟩
  intro i hh
  refine ⟨he i hh,?_⟩
  rintro s ⟨R,hn,hr',h⟩
  exact (outside_cost C hc hi hp (mem_compl.mp hh) hn h).trans hr'

theorem marked_construction (t r g : ℕ) (ht : 2 ≤ t) (hr : 0 < r)
    (hg : 0 < g) (hle : g ≤ r) (hq : t*r*(t*r+t+g)^(t*r) < Fintype.card K) :
    realizes K (t*r+t+g) (t*r) r (g+2) (parityFloor (t*r) r (g+2)) := by
  have hk := Nat.mul_pos (show 0 < t by omega) hr
  have hkt : r < t*r := by
    have hh := Nat.mul_le_mul_right r ht
    omega
  have hcard := slots_card t r g
  have hq' : r+1 < Fintype.card K := by
    have h0 := (Nat.le_self_pow hk.ne' (t*r+t+g)).trans (Nat.le_mul_of_pos_left _ hk)
    omega
  obtain ⟨A,w,hw⟩ := choose_marks r g hg hle hq'
  obtain ⟨I,hi,hc,he⟩ := mark_basis hw t
  obtain ⟨C,hC⟩ := prove_claim_13 K (Slots t r g) (checkL A w t g) (t*r) hk
    (by rw [hcard];exact hq)
  obtain ⟨F,B,hF,hs,hu⟩ := standardize C hC I hc he
  have hd := mark_dist hw F hF (by omega)
  have hcd : isCode F (g+2) := ⟨hk,by omega,full_of_dist F (by omega) hd,hd⟩
  have hp : smallParams (t*r) r (g+2) (Fintype.card (Slots t r g)) :=
    ⟨⟨hr,dvd_mul_left r t,hkt,by rw [hcard,Nat.mul_div_cancel _ hr];omega⟩,by omega⟩
  have hleft := marked_short hw F hF
  have hs' : systematicInfo F B r := ⟨hs,fun i => (mem_short F).mp (hleft (hi
    (by rw [← hu];exact mem_image.mpr ⟨i,mem_univ _,rfl⟩)))⟩
  have heq : leftSlots t r g = shortSet F r := by
    apply eq_of_subset_of_card_le hleft
    rw [(count_edges F hcd (sys_info F hs') hp).2.1,left_card,Nat.mul_div_cancel _ hr]
  rw [← hcard]
  refine attain_short F hp hd hs' ?_ (by omega)
  intro i hh
  rw [← heq,slots_compl] at hh
  apply gen_recover F hF (markWord_mem A w t g)
  · rw [markWord_nz]
    exact mem_union_right _ hh
  rw [markWord_nz,mark_size hw (by omega) hr]

def claim_16 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k r d n : ℕ), 0 < r → r < k → r ∣ k →
    2 < d → d < r+3 → n+2 = k+k/r+d → k*n^k < Fintype.card K →
    realizes K n k r d (parityFloor k r d)

theorem prove_claim_16 : claim_16 := by
  intro K f fk k r d n hr hlt hv hd hle hn hq
  have he := Nat.div_mul_cancel hv
  have ht : 2 ≤ k/r := by
    by_contra! h
    have := Nat.mul_le_mul_right r (show k/r ≤ 1 by omega)
    omega
  have h := marked_construction (K := K) (k/r) r (d-2) ht hr (by omega) (by omega)
    (by rw [he,show k+k/r+(d-2)=n by omega];exact hq)
  rw [he,show k+k/r+(d-2)=n by omega,Nat.sub_add_cancel (show 2 ≤ d by omega)] at h
  exact h

def flatOnSupport (u : ι → K) := ∀ x y, u x ≠ 0 → u y ≠ 0 → u x = u y

def distinctOnSupport (v : ι → K) := ∀ x y, v x ≠ 0 → v y ≠ 0 → v x = v y → x = y

omit [Fintype K] in
theorem drop_one {u v : ι → K} (hu : flatOnSupport u) (hv : distinctOnSupport v)
    {c b : K} (hc : c ≠ 0) (hb : b ≠ 0) :
    let D := nz (c • u + b • v)
    (nz u \ nz v) ⊆ D ∧ (nz v \ nz u) ⊆ D ∧ D ⊆ nz u ∪ nz v ∧
    ((nz u ∩ nz v) \ D).card ≤ 1 := by
  intro D
  have hd (x) : x ∈ D ↔ c*u x+b*v x ≠ 0 := mem_nz
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨ha,hb'⟩ := mem_sdiff.mp hx
    rw [hd,not_ne_iff.mp (mt mem_nz.mpr hb'),mul_zero,add_zero]
    exact mul_ne_zero hc (mem_nz.mp ha)
  · intro x hx
    obtain ⟨ha,hb'⟩ := mem_sdiff.mp hx
    rw [hd,not_ne_iff.mp (mt mem_nz.mpr hb'),mul_zero,zero_add]
    exact mul_ne_zero hb (mem_nz.mp ha)
  · intro x hx
    by_contra hn
    rw [mem_union,mem_nz,mem_nz,not_or,not_ne_iff,not_ne_iff] at hn
    exact (hd x).mp hx (by simp [hn])
  apply card_le_one.mpr
  intro x hx y hy
  simp only [mem_sdiff,mem_inter,mem_nz,hd,not_ne_iff] at hx hy
  apply hv x y hx.1.2 hy.1.2
  have he := hu x y hx.1.1 hy.1.1
  rw [he] at hx
  exact mul_left_cancel₀ hb (add_left_cancel (hx.2.trans hy.2.symm))

def claim_17 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (u v : ι → K), flatOnSupport u → distinctOnSupport v → ∀ c b : K, c ≠ 0 → b ≠ 0 →
    ∃ E ⊆ nz u ∩ nz v, ((nz u ∩ nz v) \ E).card ≤ 1 ∧
      nz (c • u + b • v) = (nz u \ nz v) ∪ E ∪ (nz v \ nz u) ∧
      Disjoint (nz u \ nz v) E ∧ Disjoint ((nz u \ nz v) ∪ E) (nz v \ nz u)

theorem prove_claim_17 : claim_17 := by
  intro K f fk ι fi di u v hu hv c b hc hb
  obtain ⟨ha,he,hD,hc'⟩ := drop_one hu hv hc hb
  let D := nz (c • u + b • v)
  refine ⟨(nz u ∩ nz v) ∩ D,inter_subset_left,?_,?_,?_,?_⟩
  · apply le_trans _ hc'
    apply card_le_card
    exact fun x hx => mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h =>
      (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)⟩
  · change D = _
    ext x
    have ha' := @ha x
    have he' := @he x
    have hD' := @hD x
    change x ∈ nz u \ nz v → x ∈ D at ha'
    change x ∈ nz v \ nz u → x ∈ D at he'
    change x ∈ D → x ∈ nz u ∪ nz v at hD'
    simp only [mem_union,mem_sdiff,mem_inter] at *
    tauto
  · apply disjoint_left.mpr
    simp only [mem_sdiff,mem_inter]
    tauto
  apply disjoint_left.mpr
  simp only [mem_sdiff,mem_inter,mem_union]
  tauto

def gap (P Q S : Finset ι) (a : ℕ) : Prop :=
  (P ∩ Q ∩ S).card < a ∨ ((P ∩ Q ∩ S).card = a ∧ ¬ P \ Q ⊆ S)

omit [Fintype ι] in
theorem gap_iff {P Q S : Finset ι} {a : ℕ} (h : (P ∩ Q).card = a+1) :
    gap P Q S a ↔ ¬(P ∩ Q ⊆ S ∨ (((P ∩ Q) \ S).card ≤ 1 ∧ P \ Q ⊆ S)) := by
  have he := card_inter_add_card_sdiff (P ∩ Q) S
  have hs : P ∩ Q ⊆ S ↔ ((P ∩ Q) \ S).card = 0 := by
    rw [card_eq_zero,sdiff_eq_empty_iff_subset]
  rw [gap,hs]
  by_cases hb : P \ Q ⊆ S <;> simp only [hb,not_true_eq_false,not_false_eq_true,and_true,and_false,or_false] <;> omega

omit [Fintype K] in
theorem block_choice {u v : ι → K} {S : Finset ι} {a : ℕ}
    (ha : (nz v ∩ nz u).card = a+1) (h : ¬gap (nz v) (nz u) S a) :
    ∃ b : K, ∀ x ∈ nz v, x ∉ S → u x + b*v x = 0 := by
  rw [gap_iff ha,not_not] at h
  rcases h with hh|⟨h1,h2⟩
  · refine ⟨0,fun x hx hn => ?_⟩
    have hz : u x = 0 := by
      by_contra hu
      exact hn (hh (mem_inter.mpr ⟨hx,mem_nz.mpr hu⟩))
    simp [hz]
  by_cases he : ((nz v ∩ nz u) \ S).Nonempty
  · obtain ⟨y,hy⟩ := he
    have hn := mem_nz.mp (mem_inter.mp (mem_sdiff.mp hy).1).1
    refine ⟨-u y/v y,fun x hx h => ?_⟩
    have hu : x ∈ nz u := by
      by_contra hd
      exact h (h2 (mem_sdiff.mpr ⟨hx,hd⟩))
    have eq := card_le_one.mp h1 x (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,hu⟩,h⟩) y hy
    rw [eq,div_mul_cancel₀ _ hn,add_neg_cancel]
  refine ⟨0,fun x hx hn => ?_⟩
  have hz : u x = 0 := by
    by_contra hu
    exact he ⟨x,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,mem_nz.mpr hu⟩,hn⟩⟩
  simp [hz]

def checkSum (u : ι → K) (v : Fin t → ι → K) (c : K) (b : Fin t → K) : ι → K :=
  c • u + ∑ i, b i • v i

omit [Fintype K] [DecidableEq ι] in
theorem checkSum_on {u : ι → K} {v : Fin t → ι → K} (c : K) (b : Fin t → K)
    (hp : packets (fun i => nz (v i)) r) {x : ι} {i : Fin t} (hi : x ∈ nz (v i)) :
    checkSum u v c b x = c * u x + b i * v i x := by
  simp only [checkSum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  intro j _ hj
  have hz : v j x = 0 := by
    by_contra hx
    exact disjoint_left.mp (hp.2 hj) (mem_nz.mpr hx) hi
  rw [hz,mul_zero]

omit [Fintype K] in
theorem checkSum_off {u : ι → K} {v : Fin t → ι → K} (c : K) (b : Fin t → K)
    {x : ι} (hx : x ∉ univ.biUnion (fun i => nz (v i))) :
    checkSum u v c b x = c * u x := by
  simp only [checkSum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  rw [sum_eq_zero,add_zero]
  intro j hj
  have hz : v j x = 0 := by
    by_contra h
    exact hx (mem_biUnion.mpr ⟨j,hj,mem_nz.mpr h⟩)
  rw [hz,mul_zero]

def blockCore (u : ι → K) (v : Fin t → ι → K) (S : Finset ι) : Prop :=
  ∀ c b, nz (checkSum u v c b) ⊆ S → checkSum u v c b = 0

omit [Fintype K] in
theorem block_test {u : ι → K} {v : Fin t → ι → K} {S : Finset ι} {a : ℕ}
    (hp : packets (fun i => nz (v i)) r)
    (ha : ∀ i, (nz (v i) ∩ nz u).card = a+1)
    (hM : (nz u \ univ.biUnion (fun i => nz (v i))).Nonempty)
    (hu : flatOnSupport u) (hv : ∀ i, distinctOnSupport (v i)) :
    let M := nz u \ univ.biUnion (fun i => nz (v i))
    blockCore u v S ↔ (∀ i, ¬nz (v i) ⊆ S) ∧
      (¬ M ⊆ S ∨ M ⊆ S ∧ ∃ i, gap (nz (v i)) (nz u) S a) := by
  intro M
  constructor
  · intro h
    constructor
    · intro i hi
      have he : checkSum u v 0 (Pi.single i 1) = v i := by
        simp [checkSum,Pi.single_apply,ite_smul]
      have hz := h 0 (Pi.single i 1) (by rwa [he])
      rw [he] at hz
      have hh := hp.1 i
      simp [hz,nz] at hh
    by_cases hm : M ⊆ S
    · refine .inr ⟨hm,?_⟩
      by_contra! hn
      choose b hb using fun i => block_choice (ha i) (hn i)
      have hall : nz (checkSum u v 1 b) ⊆ S := by
        intro x hx
        by_contra hx'
        apply mem_nz.mp hx
        by_cases hy : x ∈ univ.biUnion (fun i => nz (v i))
        · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
          rw [checkSum_on _ _ hp hi,one_mul]
          exact hb _ x hi hx'
        rw [checkSum_off _ _ hy,one_mul]
        by_contra hux
        exact hx' (hm (mem_sdiff.mpr ⟨mem_nz.mpr hux,hy⟩))
      obtain ⟨x,hx⟩ := hM
      have hh := congrFun (h 1 b hall) x
      rw [checkSum_off _ _ (mem_sdiff.mp hx).2,one_mul] at hh
      exact mem_nz.mp (mem_sdiff.mp hx).1 hh
    exact .inl hm
  rintro ⟨hf,hm⟩ c b h
  have hc : c = 0 := by
    by_contra hc
    rcases hm with hn|⟨_,i,hi⟩
    · apply hn
      intro x hx
      obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
      exact h (mem_nz.mpr (by
        rw [checkSum_off _ _ hx2]
        exact mul_ne_zero hc (mem_nz.mp hx1)))
    rw [gap_iff (ha i)] at hi
    apply hi
    by_cases hb : b i = 0
    · left
      intro x hx
      obtain ⟨hm1,hm2⟩ := mem_inter.mp hx
      apply h
      rw [mem_nz,checkSum_on _ _ hp hm1,hb,zero_mul,add_zero]
      exact mul_ne_zero hc (mem_nz.mp hm2)
    obtain ⟨_,h2,_,h4⟩ := drop_one hu (hv i) hc hb
    right
    constructor
    · rw [inter_comm] at h4
      refine le_trans (card_le_card ?_) h4
      intro x hx
      obtain ⟨h1,hn⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨h1,fun hm => hn (h ?_)⟩
      rw [mem_nz,checkSum_on _ _ hp (mem_inter.mp h1).1]
      have hmem := mem_nz.mp hm
      exact hmem
    intro x hx
    apply h
    rw [mem_nz,checkSum_on _ _ hp (mem_sdiff.mp hx).1]
    have hmem := mem_nz.mp (h2 hx)
    exact hmem
  have hb : b = 0 := by
    funext i
    by_contra hn
    apply hf i
    intro x hx
    apply h
    rw [mem_nz,checkSum_on _ _ hp hx,hc,zero_mul,zero_add]
    exact mul_ne_zero hn (mem_nz.mp hx)
  simp [checkSum,hc,hb]

def claim_18 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (t r d : ℕ) (u : ι → K) (v : Fin t → ι → K),
    0 < r → r < t*r → 2 < d → d < r+3 →
    Fintype.card ι + 2 = t*r+t+d → t*r*(Fintype.card ι)^(t*r) < Fintype.card K →
    (nz u).card + (t-1)*(d-3) = t*r+1 → packets (fun i => nz (v i)) r →
    (∀ i, (nz (v i) ∩ nz u).card = r+3-d) →
    flatOnSupport u → (∀ i, distinctOnSupport (v i)) →
    let L := Submodule.span K (insert u (Set.range v))
    let M := nz u \ univ.biUnion (fun i => nz (v i))
    M.card + 2 = d → ∀ S : Finset ι, S.card = t*r →
      (printCore L S ↔ (∀ i, ¬nz (v i) ⊆ S) ∧
        (¬ M ⊆ S ∨ M ⊆ S ∧ ∃ i, gap (nz (v i)) (nz u) S (r+2-d)))

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  let _ : Fact (Nat.Prime 53) := ⟨by decide⟩
  let u : Fin 5 → ZMod 53 := ![1,0,1,0,1]
  let v : Fin 2 → Fin 5 → ZMod 53 := ![![1,2,0,0,0],![0,0,1,2,0]]
  let P : Fin 2 → Finset (Fin 5) := ![{0,1},{2,3}]
  have hu : nz u = {0,2,4} := by
    ext i
    rw [mem_nz]
    fin_cases i <;> decide
  have hv : (fun i => nz (v i)) = P := by
    funext j
    ext i
    rw [mem_nz]
    fin_cases j <;> fin_cases i <;> decide
  have hp : packets (fun i => nz (v i)) 1 := by
    rw [hv]
    unfold packets Pairwise
    decide
  have ha : ∀ i, (nz (v i) ∩ nz u).card = 1+3-3 := by
    intro i
    rw [congrFun hv i,hu]
    fin_cases i <;> decide
  have hM : nz u \ univ.biUnion (fun i => nz (v i)) = {4} := by
    rw [hu,hv]
    decide
  let S : Finset (Fin 5) := {0,2}
  apply no_printed (Submodule.span (ZMod 53) (insert u (Set.range v))) S
  apply (h (ZMod 53) (Fin 5) 2 1 3 u v (by decide) (by decide) (by decide)
    (by decide) (by simp) (by simp [ZMod.card]) (by rw [hu];decide) hp ha
    (by unfold flatOnSupport; decide) (by unfold distinctOnSupport; decide)
    (by rw [hM]; decide) S (by decide)).mpr
  constructor
  · intro i
    rw [congrFun hv i]
    fin_cases i <;> decide
  exact Or.inl (by rw [hM]; decide)

def claim_19 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P Q S : Finset ι) (r d : ℕ),
    2 < d → d < r+3 → P.card = r+1 → (P ∩ Q).card = r+3-d →
      (P ∩ S).card = r+2-d → (P \ Q).card = d-2 ∧ gap P Q S (r+2-d)

theorem prove_claim_19 : claim_19 := by
  intro ι fi di P Q S r d hd hr hp hq hs
  have h := card_inter_add_card_sdiff P Q
  have hc : (P \ Q).card = d-2 := by omega
  refine ⟨hc,?_⟩
  have hle : P ∩ Q ∩ S ⊆ P ∩ S := inter_subset_inter inter_subset_left Subset.rfl
  rcases lt_or_eq_of_le (card_le_card hle) with hl|he
  · exact Or.inl (hl.trans_eq hs)
  refine Or.inr ⟨he.trans hs,fun hn => ?_⟩
  obtain ⟨i,hi⟩ := card_pos.mp (by show 0 < (P \ Q).card;omega)
  have hx := mem_inter.mpr ⟨(mem_sdiff.mp hi).1,hn hi⟩
  rw [← eq_of_subset_of_card_le hle he.ge] at hx
  exact (mem_sdiff.mp hi).2 (mem_inter.mp (mem_inter.mp hx).1).2

noncomputable def bitwt (x : K) : ℕ := if x = 0 then 0 else 1

omit [Fintype K] in
theorem b_zero : bitwt (0:K) = 0 := by simp [bitwt]

omit [Fintype K] in
theorem b_ne {x : K} (h : x ≠ 0) : bitwt x = 1 := by simp [bitwt,h]

omit [Fintype K] in
theorem b_le (x : K) : bitwt x ≤ 1 := by unfold bitwt;split <;> omega

def mds3 (p a b : Fin r → K) : Prop :=
  ∀ x : Fin r → K, x ≠ 0 →
    4 ≤ (nz x).card + bitwt (p ⬝ᵥ x) + bitwt (a ⬝ᵥ x) + bitwt (b ⬝ᵥ x)

omit [Fintype K] in
theorem dot_support (v x : Fin r → K) : v ⬝ᵥ x = ∑ i ∈ nz x, v i * x i := by
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  rw [not_ne_iff.mp (mt mem_nz.mpr hi),mul_zero]

omit [Fintype K] in
theorem pair_weight {a b c d x y : K} (hx : x ≠ 0) (h : a*d ≠ b*c) :
    1 ≤ bitwt (a*x+b*y) + bitwt (c*x+d*y) := by
  by_cases ha : a*x+b*y = 0
  · have hc : c*x+d*y ≠ 0 := by
      intro he
      apply mul_ne_zero (sub_ne_zero.mpr h) hx
      linear_combination d*ha - b*he
    rw [b_ne hc]
    omega
  rw [b_ne ha]
  omega

noncomputable def partner (a : K) := a / (a-1)

omit [Fintype K] in
theorem partner_ne {a b : K} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) :
    partner a ≠ partner b := by
  unfold partner
  intro h
  rw [div_eq_div_iff (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)] at h
  apply sub_ne_zero.mpr hab
  linear_combination -h

omit [Fintype K] in
theorem cross_ne {a b : K} (ha : a ≠ 1) (hb : b ≠ 1) (ha' : a ≠ 0) (hb' : b ≠ 0)
    (hab : a ≠ b) : a * partner b ≠ b * partner a := by
  unfold partner
  rw [← mul_div_assoc,← mul_div_assoc,mul_comm b a]
  intro h
  rw [div_eq_div_iff (sub_ne_zero.mpr hb) (sub_ne_zero.mpr ha)] at h
  apply mul_ne_zero (mul_ne_zero ha' hb') (sub_ne_zero.mpr hab)
  linear_combination h

omit [Fintype K] in
theorem interpolate {a : K} (ha : a ≠ 1) (b c : K) :
    a+(b-1)*(c-1)*partner a-b*c = (a-b)*(a-c)/(a-1) := by
  unfold partner
  have h := sub_ne_zero.mpr ha
  field_simp
  ring

omit [Fintype K] in
theorem three_weight {a b c x y z : K} (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hx : x ≠ 0) :
    1 ≤ bitwt (x+y+z) + bitwt (a*x+b*y+c*z) +
      bitwt (partner a*x+partner b*y+partner c*z) := by
  by_cases hp : x+y+z = 0
  · by_cases hq : a*x+b*y+c*z = 0
    · have hn : partner a*x+partner b*y+partner c*z ≠ 0 := by
        intro h
        have e1 := interpolate ha b c
        have e2 := interpolate hb b c
        have e3 := interpolate hc b c
        rw [sub_self,zero_mul,zero_div] at e2
        rw [sub_self,mul_zero,zero_div] at e3
        apply mul_ne_zero (div_ne_zero
          (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr ha)) hx
        linear_combination hq + (b-1)*(c-1)*h - b*c*hp - x*e1 - y*e2 - z*e3
      rw [b_ne hn]
      omega
    rw [b_ne hq]
    omega
  rw [b_ne hp]
  omega

omit [Fintype K] in
theorem make_mds {a : Fin r → K} (ha : Function.Injective a) (h0 : ∀ i, a i ≠ 0)
    (h1 : ∀ i, a i ≠ 1) : mds3 1 a (partner ∘ a) := by
  intro x hx
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr (mt nz_empty.mp hx))
  by_cases h4 : 4 ≤ (nz x).card
  · omega
  have hs {i : Fin r} (h : i ∈ nz x) : x i ≠ 0 := mem_nz.mp h
  rw [dot_support,dot_support a,dot_support (partner ∘ a)]
  rcases (show (nz x).card = 1 ∨ (nz x).card = 2 ∨ (nz x).card = 3 by omega) with h|h|h
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    have hxi := hs (i := i) (by rw [hi];simp)
    rw [h,hi]
    simp only [sum_singleton,Pi.one_apply,one_mul,Function.comp_apply,b_ne hxi,
      b_ne (mul_ne_zero (h0 i) hxi),b_ne (mul_ne_zero (show partner (a i) ≠ 0 from
        div_ne_zero (h0 i) (sub_ne_zero.mpr (h1 i))) hxi)]
    omega
  · obtain ⟨i,j,hi,he⟩ := card_eq_two.mp h
    have hxi := hs (i := i) (by rw [he];simp)
    have hne := ha.ne hi
    have h01 := pair_weight (a := 1) (b := 1) (c := a i) (d := a j) (y := x j)
      hxi (by simpa using hne.symm)
    have h02 := pair_weight (a := 1) (b := 1) (c := partner (a i)) (d := partner (a j))
      (y := x j) hxi (by simpa using (partner_ne (h1 i) (h1 j) hne).symm)
    have h12 := pair_weight (y := x j) hxi (cross_ne (h1 i) (h1 j) (h0 i) (h0 j) hne)
    rw [h,he]
    simp only [sum_insert (show i ∉ ({j} : Finset _) by simpa),sum_singleton,Pi.one_apply,
      Function.comp_apply,one_mul] at h01 h02 ⊢
    omega
  obtain ⟨i,j,l,hij,hil,hjl,he⟩ := card_eq_three.mp h
  have hxi := hs (i := i) (by rw [he];simp)
  have h3 := three_weight (y := x j) (z := x l) (h1 i) (h1 j) (h1 l)
    (ha.ne hij) (ha.ne hil) hxi
  rw [h,he]
  simp only [sum_insert (show i ∉ ({j,l} : Finset _) by simp [hij,hil]),
    sum_insert (show j ∉ ({l} : Finset _) by simpa),sum_singleton,
    Pi.one_apply,Function.comp_apply,one_mul,← add_assoc]
  omega

theorem mds_exists (r : ℕ) (hq : r+2 ≤ Fintype.card K) :
    ∃ p a b : Fin r → K, mds3 p a b := by
  let S := (univ : Finset K) \ {0,1}
  have hh : S.card = Fintype.card K-2 := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair zero_ne_one]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card S by rw [Fintype.card_fin,Fintype.card_coe,hh];omega)
  let a : Fin r → K := fun i => (e i).val
  have hi : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  have h0 (i) : a i ≠ 0 ∧ a i ≠ 1 := by
    simpa only [S,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or] using (e i).property
  exact ⟨1,a,partner ∘ a,make_mds hi (fun i => (h0 i).1) (fun i => (h0 i).2)⟩

omit [Fintype K] [DecidableEq ι] in
theorem weight_as_sum (x : ι → K) : (nz x).card = ∑ i, bitwt (x i) := by
  rw [nz,card_filter]
  simp [bitwt,ite_not]

omit [Fintype K] in
theorem full_parities {p a b : Fin r → K} (h : mds3 p a b) (i : Fin r) :
    p i ≠ 0 ∧ a i ≠ 0 ∧ b i ≠ 0 := by
  have hs : nz (Pi.single i (1:K)) = {i} := by
    ext j
    simp [mem_nz,Pi.single_apply]
  have hi := h (Pi.single i 1) (by intro hx;rw [hx,nz_empty.mpr rfl] at hs;simp at hs)
  simp only [hs,card_singleton,dotProduct_single,mul_one] at hi
  have hp := b_le (p i)
  have ha := b_le (a i)
  have hb := b_le (b i)
  refine ⟨fun he => ?_,fun he => ?_,fun he => ?_⟩ <;> rw [he,b_zero] at hi <;> omega

omit [Fintype K] in
theorem parity_ratio {p a b : Fin r → K} (h : mds3 p a b) {i j : Fin r} (hij : i ≠ j) :
    a i - (a j / b j) * b i ≠ 0 := by
  have hb := (full_parities h j).2.2
  let x : Fin r → K := Pi.single i 1 - Pi.single j (b i / b j)
  have hx : x ≠ 0 := by
    intro he
    have hh := congrFun he i
    simp [x,hij] at hh
  have hs : (nz x).card ≤ 2 := by
    have hsub : nz x ⊆ {i,j} := by
      intro z hz
      by_contra h
      simp only [mem_insert,mem_singleton,not_or] at h
      exact mem_nz.mp hz (by simp [x,h])
    exact (card_le_card hsub).trans_eq (card_pair hij)
  intro hh
  have ha : a ⬝ᵥ x = 0 := by
    rw [show x = _ from rfl,dotProduct_sub,dotProduct_single,dotProduct_single,mul_one,
      ← mul_div_assoc,← div_mul_eq_mul_div]
    exact hh
  have hz : b ⬝ᵥ x = 0 := by
    simp only [x,dotProduct_sub,dotProduct_single,mul_one]
    rw [mul_comm (b j),div_mul_cancel₀ _ hb,sub_self]
  have hi := h _ hx
  rw [ha,hz,b_zero] at hi
  have := b_le (p ⬝ᵥ x)
  omega

def anyMdsExpansion : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (r : ℕ) (p a b : Fin r → K),
    mds3 p a b → (nz p).card = r ∧ (nz a).card = r ∧ (nz b).card = r ∧
    ∀ j : Fin r, ∃ (α : Fin r → K) (c : K), c ≠ 0 ∧ (∀ i, i ≠ j → α i ≠ 0) ∧
      a = (∑ i ∈ univ.erase j, α i • (Pi.single i (1:K))) + c • b

theorem mds_expansion : anyMdsExpansion := by
  intro K f fk r p a b hm
  have hwt (v : Fin r → K) (hn : ∀ i, v i ≠ 0) : (nz v).card = r := by
    simp [nz,hn]
  refine ⟨hwt p (fun i => (full_parities hm i).1),hwt a (fun i => (full_parities hm i).2.1),
    hwt b (fun i => (full_parities hm i).2.2),?_⟩
  intro j
  have hn := (full_parities hm j).2
  refine ⟨fun i => a i - a j / b j * b i, a j / b j,div_ne_zero hn.1 hn.2,
    fun i h => parity_ratio hm h,?_⟩
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.single_apply,
    mul_ite,mul_one,mul_zero,sum_ite_eq]
  by_cases h : i = j
  · subst i
    simp [hn.2]
  simp [h]

abbrev Glue (t r : ℕ) := (Fin t × Fin r) ⊕ (Fin t ⊕ Bool)

def glueUnit (t r : ℕ) : Fin (t*r) ↪ Glue t r :=
  finProdFinEquiv.symm.toEmbedding.trans Function.Embedding.inl

def pieces (x : Fin (t*r) → K) (i : Fin t) (j : Fin r) : K :=
  x (finProdFinEquiv (i,j))

def spread (v : Fin r → K) (t : ℕ) (z : Fin (t*r)) : K :=
  v (finProdFinEquiv.symm z).2

def localCol (v : Fin r → K) (i : Fin t) (z : Fin (t*r)) : K :=
  if (finProdFinEquiv.symm z).1 = i then v (finProdFinEquiv.symm z).2 else 0

def glue (p a b : Fin r → K) (t : ℕ) : Glue t r → Fin (t*r) → K
  | .inl z => Pi.single (finProdFinEquiv z) 1
  | .inr (.inl i) => localCol p i
  | .inr (.inr true) => spread a t
  | .inr (.inr false) => spread b t

omit [Fintype K] in
theorem glue_sys (p a b : Fin r → K) (t : ℕ) : systematic (glue p a b t) (glueUnit t r) := by
  intro i
  change (Pi.single (finProdFinEquiv ((@finProdFinEquiv t r).symm i)) 1 : Fin (t*r) → K) = Pi.single i 1
  rw [Equiv.apply_symm_apply]

omit [Fintype K] in
theorem spread_eval (v : Fin r → K) (x : Fin (t*r) → K) :
    spread v t ⬝ᵥ x = v ⬝ᵥ ∑ i, pieces x i := by
  rw [dotProduct,dotProduct_sum,← (@finProdFinEquiv t r).sum_comp,Fintype.sum_prod_type]
  simp [spread,pieces,dotProduct]

omit [Fintype K] in
theorem local_eval (v : Fin r → K) (x : Fin (t*r) → K) (i : Fin t) :
    localCol v i ⬝ᵥ x = v ⬝ᵥ pieces x i := by
  rw [dotProduct,← (@finProdFinEquiv t r).sum_comp,Fintype.sum_prod_type]
  simp [localCol,pieces,dotProduct,ite_mul,sum_ite_irrel]

omit [Fintype K] in
theorem glue_weight (p a b : Fin r → K) (x : Fin (t*r) → K) :
    (nz (enc (glue p a b t) x)).card =
      (∑ i, ((nz (pieces x i)).card + bitwt (p ⬝ᵥ pieces x i))) +
      bitwt (a ⬝ᵥ ∑ i, pieces x i) + bitwt (b ⬝ᵥ ∑ i, pieces x i) := by
  rw [weight_as_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib]
  simp only [enc,glue,local_eval,spread_eval,single_dotProduct,one_mul,
    weight_as_sum,pieces,add_assoc]

omit [Fintype K] in
theorem glue_dist {p a b : Fin r → K} (hm : mds3 p a b) (t : ℕ) :
    distAtLeast (glue p a b t) 4 := by
  intro x hx
  rw [glue_weight]
  let w := fun i => (nz (pieces x i)).card + bitwt (p ⬝ᵥ pieces x i)
  have dbl (i) (h : pieces x i ≠ 0) : 2 ≤ w i := by
    have hs := hm _ h
    have := b_le (a ⬝ᵥ pieces x i)
    have := b_le (b ⬝ᵥ pieces x i)
    unfold w
    omega
  obtain ⟨i,hi⟩ : ∃ i, pieces x i ≠ 0 := by
    by_contra! h
    apply hx
    funext z
    obtain ⟨⟨i,j⟩,rfl⟩ := (@finProdFinEquiv t r).surjective z
    exact congrFun (h i) j
  have hh := dbl i hi
  have hle : w i ≤ ∑ j, w j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  by_cases he : ∀ j, j ≠ i → pieces x j = 0
  · rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ h => he j h)]
    exact le_trans (hm _ hi) (Nat.add_le_add_right (Nat.add_le_add_right hle _) _)
  push Not at he
  obtain ⟨j,hj,hn⟩ := he
  have hsum : w i + w j ≤ ∑ u, w u := by
    rw [← sum_pair (Ne.symm hj)]
    exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h' := dbl j hn
  exact (show 4 ≤ ∑ u, w u by omega).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

def claim_20 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (r : ℕ) (hr : 0 < r) (p a b : Fin r → K),
    mds3 p a b → (nz p).card = r ∧ (nz a).card = r ∧ (nz b).card = r ∧
    let last : Fin r := ⟨r-1,by omega⟩
    ∃ α : Fin r → K, (∀ i, α i ≠ 0) ∧
      a = (∑ i ∈ univ.erase last, α i • (Pi.single i (1:K))) + α last • b

theorem prove_claim_20 : claim_20 := by
  intro K f fk r hr p a b hm
  obtain ⟨hp,ha,hb,h⟩ := mds_expansion K r p a b hm
  refine ⟨hp,ha,hb,?_⟩
  let last : Fin r := ⟨r-1,by omega⟩
  obtain ⟨β,c,hc,hβ,he⟩ := h last
  let α := fun i => if i = last then c else β i
  refine ⟨α,fun i => by unfold α;split <;> [exact hc; exact hβ i (by assumption)],?_⟩
  have hsum : (∑ i ∈ univ.erase last, α i • Pi.single i (1:K)) =
      ∑ i ∈ univ.erase last, β i • Pi.single i (1:K) :=
    sum_congr rfl fun i hi => by rw [show α i = β i from ite_eq_right (mem_erase.mp hi).1]
  change a = (∑ i ∈ univ.erase last, α i • Pi.single i (1:K)) + α last • b
  rwa [hsum,show α last = c from ite_eq_left rfl]

def claim_21 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (t r : ℕ) (p a b : Fin r → K),
    mds3 p a b → systematic (glue p a b t) (glueUnit t r) ∧
    (∀ x : Fin (t*r) → K,
      (∀ i j, enc (glue p a b t) x (.inl (i,j)) = pieces x i j) ∧
      (∀ i, enc (glue p a b t) x (.inr (.inl i)) = p ⬝ᵥ pieces x i) ∧
      enc (glue p a b t) x (.inr (.inr true)) = a ⬝ᵥ ∑ i, pieces x i ∧
      enc (glue p a b t) x (.inr (.inr false)) = b ⬝ᵥ ∑ i, pieces x i) ∧
    distAtLeast (glue p a b t) 4

theorem prove_claim_21 : claim_21 := by
  intro K f fk t r p a b h
  refine ⟨glue_sys p a b t,fun x => ⟨?_,fun i => local_eval p x i,spread_eval a x,spread_eval b x⟩,
    glue_dist h t⟩
  intro i j
  simp [enc,glue,pieces,single_dotProduct]

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem supported_space {B : Fin k ↪ ι} (hs : systematic C B)
    {v : Fin k → K} {S : Finset ι} (hv : ∀ i, v i ≠ 0 → B i ∈ S) :
    v ∈ space C S := by
  have he : v = ∑ i, v i • C (B i) := by
    funext j
    unfold systematic at hs
    simp [hs,Pi.single_apply,mul_ite]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  by_cases hn : v i = 0
  · simp [hn]
  exact Submodule.smul_mem _ _ (mem_space C (hv i hn))

omit [Fintype K] in
theorem glue_member (x : Fin t × Fin r) (S : Finset (Fin t × Fin r)) :
    glueUnit t r (finProdFinEquiv x) ∈ S.map Function.Embedding.inl ↔ x ∈ S := by
  change Sum.inl ((@finProdFinEquiv t r).symm (finProdFinEquiv x)) ∈ _ ↔ _
  rw [Equiv.symm_apply_apply]
  simp

omit [Fintype K] in
theorem local_recover (p a b : Fin r → K) (i : Fin t) :
    recover (glue p a b t) (.inr (.inl i)) r := by
  let S : Finset (Fin t × Fin r) := {i} ×ˢ univ
  refine ⟨S.map Function.Embedding.inl,by simp,by simp [S],?_⟩
  apply supported_space _ (glue_sys p a b t)
  intro z hz
  obtain ⟨⟨u,v⟩,rfl⟩ := (@finProdFinEquiv t r).surjective z
  rw [glue_member,show S = _ from rfl,mem_product,mem_singleton]
  simp only [glue,localCol,Equiv.symm_apply_apply] at hz
  exact ⟨by split at hz <;> simp_all,mem_univ _⟩

omit [Fintype K] in
theorem leaf_recover {p a b : Fin r → K} (hm : mds3 p a b) (i : Fin t) (j : Fin r) :
    recover (glue p a b t) (.inl (i,j)) r := by
  let S := ({i} : Finset (Fin t)) ×ˢ (univ.erase j)
  let R : Finset (Glue t r) := insert (.inr (.inl i)) (S.map Function.Embedding.inl)
  have hr : R.card ≤ r := by
    rw [show R = _ from rfl,card_insert_of_notMem (by simp),card_map,card_product,
      card_singleton,one_mul,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
    have := j.isLt
    omega
  refine ⟨R,by simp [R,S],hr,?_⟩
  let F := glue p a b t
  have h : F (.inr (.inl i)) - p j • F (.inl (i,j)) ∈ space F R := by
    apply supported_space _ (glue_sys p a b t)
    intro z hz
    obtain ⟨⟨u,v⟩,rfl⟩ := (@finProdFinEquiv t r).surjective z
    apply mem_insert_of_mem
    rw [glue_member]
    simp only [F,glue,localCol,Equiv.symm_apply_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Pi.single_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq] at hz
    by_cases hu : u = i
    · subst u
      by_cases hv : v = j
      · subst v
        simp at hz
      simp [S,hv]
    simp [hu] at hz
  apply (Submodule.smul_mem_iff _ (full_parities hm j).1).mp
  have h' := Submodule.sub_mem _ (mem_space F (show Sum.inr (Sum.inl i) ∈ R by simp [R])) h
  rwa [sub_sub_cancel] at h'

omit [Fintype K] in
theorem global_recover {p a b : Fin r → K} (hm : mds3 p a b) (t : ℕ)
    (j : Fin r) (z : Bool) : recover (glue p a b t) (.inr (.inr z)) (t*r-t+1) := by
  let S := (univ : Finset (Fin t)) ×ˢ (univ.erase j)
  let R : Finset (Glue t r) := insert (.inr (.inr (!z))) (S.map Function.Embedding.inl)
  have hr : R.card ≤ t*r-t+1 := by
    rw [show R = _ from rfl,card_insert_of_notMem (by simp),card_map,card_product,
      card_univ,Fintype.card_fin,card_erase_of_mem (mem_univ j),card_univ,
      Fintype.card_fin,Nat.mul_sub,mul_one]
  refine ⟨R,by cases z <;> simp [R],hr,?_⟩
  let F := glue p a b t
  let c := if z then a j / b j else b j / a j
  have h : F (.inr (.inr z)) - c • F (.inr (.inr (!z))) ∈ space F R := by
    apply supported_space _ (glue_sys p a b t)
    intro u hu
    obtain ⟨⟨i,v⟩,rfl⟩ := (@finProdFinEquiv t r).surjective u
    apply mem_insert_of_mem
    rw [glue_member]
    by_cases hv : v = j
    · subst v
      obtain ⟨_,ha,hb⟩ := full_parities hm j
      cases z <;> simp [F,glue,spread,c,ha,hb] at hu
    simp [S,hv]
  have h' := Submodule.add_mem _ h (Submodule.smul_mem _ c
    (mem_space F (show Sum.inr (Sum.inr (!z)) ∈ R by simp [R])))
  rwa [sub_add_cancel] at h'

def glueL (t r : ℕ) : Finset (Glue t r) :=
  univ.map (Function.Embedding.inl.trans Function.Embedding.inr)

def glueH (t r : ℕ) : Finset (Glue t r) :=
  univ.map (Function.Embedding.inr.trans Function.Embedding.inr)

theorem glue_split (t r : ℕ) :
    partition3 (units (glueUnit t r)) (glueL t r) (glueH t r) ∧
    (glueL t r).card = t ∧ (glueH t r).card = 2 := by
  have he : units (glueUnit t r) =
      (univ : Finset (Fin t × Fin r)).map Function.Embedding.inl := by
    ext v
    rcases v with v|v
    · have h : glueUnit t r (finProdFinEquiv v) = Sum.inl v := by
        change Sum.inl ((@finProdFinEquiv t r).symm (finProdFinEquiv v)) = _
        rw [Equiv.symm_apply_apply]
      exact iff_of_true (h ▸ unit_mem (glueUnit t r) (finProdFinEquiv v)) (by simp)
    simp [units,glueUnit]
  rw [he]
  refine ⟨⟨?_,?_,?_,?_⟩,by simp [glueL],by simp [glueH]⟩
  · apply disjoint_left.mpr
    rintro (x|x) <;> simp [glueL]
  · apply disjoint_left.mpr
    rintro (x|x) <;> simp [glueH]
  · apply disjoint_left.mpr
    rintro (x|x|x) <;> simp [glueH,glueL]
  ext i
  rcases i with i|i|i <;> simp [glueH,glueL]

theorem glue_attain {p a b : Fin r → K} (hm : mds3 p a b) (ht : 2 ≤ t) (hr : 0 < r) :
    realizes K (t*r+t+2) (t*r) r 4 (t*r-t+1) := by
  let F := glue p a b t
  let B := glueUnit t r
  have hcard : Fintype.card (Glue t r) = t*r+t+2 := by simp [Glue,add_assoc]
  have hv := dvd_mul_left r t
  have hh := Nat.mul_le_mul_right r ht
  have hlt : r < t*r := by omega
  have hp : structural (t*r) r 4 (Fintype.card (Glue t r)) :=
    ⟨hr,hv,hlt,by rw [hcard,Nat.mul_div_cancel _ hr]⟩
  have hd := glue_dist hm t
  have hc : isCode F 4 := ⟨by omega,by decide,full_of_dist F (by decide) hd,hd⟩
  have hs : systematicInfo F B r := by
    refine ⟨glue_sys p a b t,?_⟩
    intro z
    exact leaf_recover hm ((@finProdFinEquiv t r).symm z).1 ((@finProdFinEquiv t r).symm z).2
  have hi := sys_info F hs
  obtain ⟨hpart,hl,hg⟩ := glue_split t r
  have hloc : glueL t r ⊆ shortSet F r := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (mem_short F).mpr (local_recover p a b i)
  have he := tight_dist F hc hi hr (by
    unfold optimalLen
    rw [ceil_eq_of_dvd hr hv]
    exact hp.2.2.2)
  refine ⟨Glue t r,inferInstance,inferInstance,hcard,F,B,_,_,hc,he,hs,hpart,
    by rw [hl,Nat.mul_div_cancel _ hr],hg,fun i hh => cost_low F hc hi hp (hloc hh),?_⟩
  intro i hi'
  have hu : recover F i (t*r-t+1) := by
    obtain ⟨z,_,rfl⟩ := mem_map.mp hi'
    exact global_recover hm t ⟨0,hr⟩ z
  by_cases hr' : r = 1
  · have h1 : t*r-t+1 = r := by rw [hr',mul_one,Nat.sub_self]
    rw [h1] at hu ⊢
    exact cost_low F hc hi hp ((mem_short F).mpr hu)
  have hsm : smallParams (t*r) r 4 (Fintype.card (Glue t r)) := ⟨hp,by omega⟩
  have heq : units B ∪ glueL t r = shortSet F r := by
    apply eq_of_subset_of_card_le (union_subset (units_subset F hs) hloc)
    rw [card_union_of_disjoint hpart.1,hl,units_card,(count_edges F hc hi hsm).2.1,
      Nat.mul_div_cancel _ hr]
  have hn : i ∉ shortSet F r := by
    rw [← heq]
    exact fun h => disjoint_left.mp (disjoint_union_left.mpr ⟨hpart.2.1,hpart.2.2.1⟩) h hi'
  refine ⟨hu,?_⟩
  rintro s ⟨R,hni,hR,hrec⟩
  have hb := (outside_cost F hc hi hsm hn hni hrec).trans hR
  rw [parityFloor,Nat.mul_div_cancel _ hr,show 4-3=1 by decide,mul_one] at hb
  have := Nat.le_mul_of_pos_right t hr
  omega

def claim_22 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k r n : ℕ), 0 < r → r < k → r ∣ k →
    r+2 ≤ Fintype.card K → n = k+k/r+2 → realizes K n k r 4 (k-k/r+1)

theorem prove_claim_22 : claim_22 := by
  intro K f fk k r n hr hlt hv hq hn
  obtain ⟨p,a,b,hm⟩ := mds_exists r hq
  have he := Nat.div_mul_cancel hv
  have ht : 2 ≤ k/r := by
    by_contra! h
    have := Nat.mul_le_mul_right r (show k/r ≤ 1 by omega)
    omega
  have h := glue_attain hm ht hr
  rwa [he,← hn] at h

noncomputable def nbr (J : Finset ι) (I : Finset (Fin k)) : Finset ι :=
  J.filter (fun j => ∃ i ∈ I, C j i ≠ 0)

def hall (I : Finset (Fin k)) (J : Finset ι) : Prop :=
  ∀ S ⊆ I, S.card ≤ (nbr C J S).card

def strictHall (I : Finset (Fin k)) (J : Finset ι) : Prop :=
  ∀ S ⊆ I, S.Nonempty → S.card < (nbr C J S).card

def hasMatch (I : Finset (Fin k)) (J : Finset ι) : Prop :=
  ∃ f : I → ι, Function.Injective f ∧ ∀ i, f i ∈ J ∧ C (f i) i.val ≠ 0

def perfect (I : Finset (Fin k)) (J : Finset ι) : Prop :=
  hasMatch C I J ∧ I.card = J.card

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem nbr_mem {J : Finset ι} {I : Finset (Fin k)} {j : ι} :
    j ∈ nbr C J I ↔ j ∈ J ∧ ∃ i ∈ I, C j i ≠ 0 := mem_filter

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem nbr_mono {J : Finset ι} {S I : Finset (Fin k)} (h : S ⊆ I) :
    nbr C J S ⊆ nbr C J I := by
  intro j hj
  obtain ⟨hj,i,hi,hne⟩ := (nbr_mem C).mp hj
  exact (nbr_mem C).mpr ⟨hj,i,h hi,hne⟩

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem nbr_subset (J : Finset ι) (I : Finset (Fin k)) : nbr C J I ⊆ J := filter_subset _ _

omit [Fintype K] [Fintype ι] in
theorem hall_match (I : Finset (Fin k)) (J : Finset ι) :
    hall C I J ↔ hasMatch C I J := by
  let T : I → Finset ι := fun i => J.filter (fun j => C j i.val ≠ 0)
  have he (S : Finset I) : S.biUnion T = nbr C J (S.image Subtype.val) := by
    ext j
    simp only [T,mem_biUnion,mem_filter,nbr_mem,mem_image]
    constructor
    · rintro ⟨i,hi,hj,hn⟩
      exact ⟨hj,i.val,⟨i,hi,rfl⟩,hn⟩
    rintro ⟨hj,_,⟨i,hi,rfl⟩,hn⟩
    exact ⟨i,hi,hj,hn⟩
  have hiff := all_card_le_biUnion_card_iff_exists_injective T
  have hm : hasMatch C I J ↔ ∃ f, Function.Injective f ∧ ∀ i, f i ∈ T i := by
    simp only [hasMatch,T,mem_filter]
  rw [hm,← hiff]
  constructor
  · intro h S
    rw [he,← card_image_of_injective S (Subtype.val_injective)]
    apply h
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact a.property
  intro h S hs
  let U := I.attach.filter (fun i => i.val ∈ S)
  have hu : U.image Subtype.val = S := by
    ext i
    constructor
    · rintro hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp ha).2
    intro hi
    exact mem_image.mpr ⟨⟨i,hs hi⟩, mem_filter.mpr ⟨mem_attach _ _,hi⟩,rfl⟩
  have hh := h U
  rw [he,← card_image_of_injective U (Subtype.val_injective),hu] at hh
  exact hh

omit [Fintype K] [Fintype ι] in
theorem matched_minor {I : Finset (Fin k)} {J : Finset ι} (h : hall C I J) :
    ∃ T ⊆ J, perfect C I T := by
  obtain ⟨f,hi,hf⟩ := (hall_match C I J).mp h
  refine ⟨univ.image f,?_,⟨f,hi,fun i => ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,(hf i).2⟩⟩,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact (hf i).1
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]

def submat (I : Finset (Fin k)) (J : Finset ι) : Matrix I J K :=
  Matrix.of fun i j => C j.val i.val

def corrects (I : Finset (Fin k)) (J : Finset ι) : Prop :=
  ∀ x y : Fin k → K, (∀ i ∉ I, x i = y i) → (∀ j ∈ J, enc C x j = enc C y j) → x = y

def pyramid : Prop :=
  ∀ I : Finset (Fin k), ∀ J : Finset ι, hall C I J → corrects C I J

def graphGP : Prop :=
  ∀ I : Finset (Fin k), ∀ J : Finset ι, perfect C I J → Function.Bijective (submat C I J).mulVec

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem correct_zero (I : Finset (Fin k)) (J : Finset ι) :
    corrects C I J ↔ ∀ x, nz x ⊆ I → (∀ j ∈ J, enc C x j = 0) → x = 0 := by
  constructor
  · intro h x hx he
    exact h x 0 (fun i hi => not_ne_iff.mp (fun hn => hi (hx (mem_nz.mpr hn))))
      (fun j hj => by rw [he j hj,enc,dotProduct_zero])
  intro h x y hx he
  apply sub_eq_zero.mp
  apply h
  · intro i hi
    by_contra hn
    exact mem_nz.mp hi (sub_eq_zero.mpr (hx _ hn))
  intro j hj
  rw [enc,dotProduct_sub]
  exact sub_eq_zero.mpr (he _ hj)

def liftRows (I : Finset (Fin k)) (x : I → K) (i : Fin k) : K :=
  if h : i ∈ I then x ⟨i,h⟩ else 0

omit [Fintype K] in
theorem lift_in (I : Finset (Fin k)) (x : I → K) : nz (liftRows I x) ⊆ I := by
  intro i hi
  by_contra hn
  exact mem_nz.mp hi (by simp [liftRows,hn])

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem row_eval {I : Finset (Fin k)} {J : Finset ι} {x : Fin k → K} (h : nz x ⊆ I) (j : J) :
    (submat C I J).transpose.mulVec (fun i => x i.val) j = enc C x j.val := by
  rw [enc,dotProduct]
  change (∑ i : I, C j.val i.val * x i.val) = _
  rw [sum_coe_sort I (fun i => C j.val i * x i)]
  apply sum_subset (subset_univ _)
  intro i _ hi
  have hz : x i = 0 := not_ne_iff.mp (fun hn => hi (h (mem_nz.mpr hn)))
  rw [hz,mul_zero]

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem correct_rank (I : Finset (Fin k)) (J : Finset ι) :
    corrects C I J ↔ (submat C I J).rank = I.card := by
  have he : Function.Injective (submat C I J).transpose.mulVec ↔
      (submat C I J).rank = I.card := by
    rw [Matrix.mulVec_injective_iff,Matrix.col_transpose,linearIndependent_iff_card_eq_finrank_span,
      Matrix.rank_eq_finrank_span_row,Fintype.card_coe,Set.finrank]
    exact eq_comm
  rw [← he]
  constructor
  · intro h x y hx
    have hxy : liftRows I x = liftRows I y := by
      apply h
      · intro i hi
        simp [liftRows,hi]
      intro j hj
      have he1 := row_eval C (lift_in I x) (⟨j,hj⟩ : J)
      have he2 := row_eval C (lift_in I y) (⟨j,hj⟩ : J)
      have hel (z : I → K) : (fun i : I => liftRows I z i.val) = z := by
        funext i
        simp [liftRows,i.property]
      rw [hel] at he1 he2
      exact he1.symm.trans ((congrFun hx _).trans he2)
    funext i
    simpa [liftRows,i.property] using congrFun hxy i.val
  intro h
  rw [correct_zero]
  intro x hx h0
  have he : (fun i : I => x i.val) = 0 := by
    apply h
    rw [Matrix.mulVec_zero]
    ext j
    rw [row_eval C hx,h0 j j.property,Pi.zero_apply]
  funext i
  by_cases hi : i ∈ I
  · exact congrFun he ⟨i,hi⟩
  exact not_ne_iff.mp fun hn => hi (hx (mem_nz.mpr hn))

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem square_minor {I : Finset (Fin k)} {J : Finset ι} (hc : I.card = J.card) :
    corrects C I J ↔ Function.Bijective (submat C I J).mulVec := by
  rw [correct_rank,Function.Bijective,Matrix.mulVec_injective_iff,
    linearIndependent_iff_card_eq_finrank_span,Set.finrank,
    ← Matrix.rank_eq_finrank_span_cols,Matrix.mulVec_surjective_iff_rank_eq_card,
    Fintype.card_coe,Fintype.card_coe,← hc]
  exact ⟨fun h => ⟨h.symm,h⟩,And.right⟩

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem correct_hall {I : Finset (Fin k)} {J : Finset ι} (h : corrects C I J) : hall C I J := by
  intro S hs
  have hh : corrects C S (nbr C J S) := by
    rw [correct_zero] at h ⊢
    intro x hx he
    apply h x (hx.trans hs)
    intro j hj
    by_cases hm : j ∈ nbr C J S
    · exact he j hm
    rw [enc,dot_support]
    apply sum_eq_zero
    intro i hi
    have h0 : C j i = 0 := not_ne_iff.mp fun hn => hm ((nbr_mem C).mpr ⟨hj,i,hx hi,hn⟩)
    rw [h0,zero_mul]
  have hr := (submat C S (nbr C J S)).rank_le_card_width
  rwa [(correct_rank C _ _).mp hh,Fintype.card_coe] at hr

omit [Fintype K] [Fintype ι] in
theorem pyramid_iff : pyramid C ↔ graphGP C := by
  constructor
  · intro h I J hm
    exact (square_minor C hm.2).mp (h _ _ ((hall_match C I J).mpr hm.1))
  intro h I J hm
  obtain ⟨T,ht,hT⟩ := matched_minor C hm
  have hc := (square_minor C hT.2).mpr (h I T hT)
  exact fun x y hx hy => hc x y hx (fun i h => hy i (ht h))

def claim_23 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ I J, (corrects C I J → hall C I J) ∧
      (hall C I J ↔ hasMatch C I J)

theorem prove_claim_23 : claim_23 := by
  intro K f fk ι fi di k C I J
  exact ⟨correct_hall C,hall_match C I J⟩

def claim_24 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), pyramid C ↔ graphGP C

theorem prove_claim_24 : claim_24 := by
  intro K f fk ι fi di k C
  exact pyramid_iff C

noncomputable def unionN (J : Finset ι) := J.biUnion fun j => nz (C j)

noncomputable def combine (μ : ι → K) : Fin k → K := ∑ j, μ j • C j

def eliminated (I : Finset (Fin k)) (J : Finset ι) : Prop :=
  ∃ μ : ι → K, nz μ = J ∧ I = unionN C J \ nz (combine C μ)

def printedStrict (I : Finset (Fin k)) (J : Finset ι) : Prop :=
  ∀ S ⊆ I, S.card < (nbr C J S).card

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem empty_strict (I : Finset (Fin k)) (J : Finset ι) : ¬printedStrict C I J := by
  intro h
  have hh := h ∅ (empty_subset _)
  simp [nbr] at hh

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem union_mem {J : Finset ι} {i : Fin k} :
    i ∈ unionN C J ↔ ∃ j ∈ J, C j i ≠ 0 := by simp only [unionN,mem_biUnion,mem_nz]

omit [Fintype K] [DecidableEq ι] in
theorem combo_supported (μ : ι → K) :
    nz (combine C μ) ⊆ unionN C (nz μ) := by
  intro i hi
  by_contra hn
  apply mem_nz.mp hi
  rw [combine,Finset.sum_apply i _ (fun j => μ j • C j)]
  apply sum_eq_zero
  intro j _
  by_cases h : μ j = 0
  · simp [h]
  have hz : C j i = 0 := not_ne_iff.mp (fun he => hn
    ((union_mem C).mpr ⟨j,mem_nz.mpr h,he⟩))
  simp [hz]

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem nbr_inhabited {S : Finset (Fin k)} {J : Finset ι}
    (hs : S ⊆ unionN C J) (hn : S.Nonempty) : (nbr C J S).Nonempty := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj,he⟩ := (union_mem C).mp (hs hi)
  exact ⟨j,(nbr_mem C).mpr ⟨hj,i,hi,he⟩⟩

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem tight_neighborhood {I : Finset (Fin k)} {J : Finset ι}
    (hs : I ⊆ unionN C J) (hh : ¬ strictHall C I J) :
    ∃ S ⊆ I, S.Nonempty ∧ S.card = (nbr C J S).card ∧ hall C S (nbr C J S) := by
  unfold strictHall at hh
  push Not at hh
  let B := I.powerset.filter fun S => S.Nonempty ∧ (nbr C J S).card ≤ S.card
  have hb : B.Nonempty := by
    obtain ⟨S,hS,hn,hc⟩ := hh
    exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hS,hn,hc⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image B Finset.card hb
  obtain ⟨hsub,hn,hc⟩ := mem_filter.mp hS
  have hsi := mem_powerset.mp hsub
  have less (T) (ht : T ⊆ S) (hn : T.Nonempty) (hl : T.card < S.card) :
      T.card < (nbr C J T).card := by
    by_contra! hb
    exact hl.not_ge (hmin T (mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hsi),hn,hb⟩))
  have he : S.card = (nbr C J S).card := by
    have hpos := card_pos.mpr (nbr_inhabited C (hsi.trans hs) hn)
    obtain ⟨i,hi⟩ := hn
    by_cases hu : 1 < S.card
    · have h1 := card_erase_of_mem hi
      have hle := less (S.erase i) (erase_subset _ _) (card_pos.mp (by omega)) (by omega)
      have h2 := card_le_card (nbr_mono C (J := J) (erase_subset i S))
      omega
    omega
  refine ⟨S,hsi,hn,he,?_⟩
  intro T ht
  have heq : nbr C (nbr C J S) T = nbr C J T := by
    ext j
    rw [nbr_mem,nbr_mem,nbr_mem]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨(nbr_mem C).mp (nbr_mono C ht ((nbr_mem C).mpr h)),h.2⟩⟩
  rw [heq]
  by_cases h0 : T.Nonempty
  · rcases lt_or_eq_of_le (card_le_card ht) with hl|he'
    · exact (less T ht h0 hl).le
    rw [eq_of_subset_of_card_le ht he'.ge]
    exact he.le
  rw [not_nonempty_iff_eq_empty.mp h0,card_empty]
  exact Nat.zero_le _

omit [Fintype K] [DecidableEq ι] in
theorem neighbor_eq {μ : ι → K} (S : Finset (Fin k)) :
    (submat C S (nbr C (nz μ) S)).mulVec (fun j => μ j.val) =
      fun i => combine C μ i.val := by
  funext i
  let T := nbr C (nz μ) S
  change (∑ j : T, C j.val i.val * μ j.val) = (∑ j, μ j • C j) i.val
  rw [sum_coe_sort T (fun j => C j i.val * μ j),Finset.sum_apply _ _ (fun j => μ j • C j)]
  simp only [Pi.smul_apply,smul_eq_mul,mul_comm (μ _)]
  apply sum_subset (subset_univ _)
  intro j _ hj
  by_cases h : μ j = 0
  · rw [h,mul_zero]
  have hz : C j i.val = 0 := not_ne_iff.mp fun he => hj ((nbr_mem C).mpr
    ⟨mem_nz.mpr h,i.val,i.property,he⟩)
  rw [hz,zero_mul]

omit [Fintype K] in
theorem eliminations_strict (hg : graphGP C) {I : Finset (Fin k)} {J : Finset ι}
    (he : eliminated C I J) : strictHall C I J := by
  obtain ⟨μ,rfl,rfl⟩ := he
  by_contra hn
  obtain ⟨S,hS,hN,hc,hH⟩ := tight_neighborhood C sdiff_subset hn
  have hm := (hall_match C _ _).mp hH
  have h := (hg _ _ ⟨hm,hc⟩).1
  have hz : (fun j : nbr C (nz μ) S => μ j.val) = 0 := by
    apply h
    rw [neighbor_eq,Matrix.mulVec_zero]
    funext i
    exact not_ne_iff.mp (mt mem_nz.mpr (mem_sdiff.mp (hS i.property)).2)
  obtain ⟨j,hj⟩ := nbr_inhabited C (hS.trans sdiff_subset) hN
  exact mem_nz.mp (nbr_subset C _ _ hj) (congrFun hz ⟨j,hj⟩)

def toyParity (_ : Bool) (_ : Fin 1) : ZMod 2 := 1

theorem toyGP : graphGP toyParity := by
  rw [← pyramid_iff]
  intro I J hh
  rw [correct_zero]
  intro x hx he
  by_contra hn
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr (mt nz_empty.mp hn))
  have h0 := (hp.trans_le (hh _ hx)).trans_le (card_le_card (nbr_subset toyParity _ _))
  obtain ⟨j,hj⟩ := card_pos.mp h0
  have h := he j hj
  simp [enc,toyParity,dotProduct] at h
  apply hn
  funext i
  rw [Subsingleton.elim i 0]
  exact h

theorem toy_elim : eliminated toyParity univ univ := by
  refine ⟨1,by simp [nz],?_⟩
  ext i
  rw [mem_sdiff,union_mem,mem_nz]
  simp [combine,toyParity]
  rw [Subsingleton.elim i 0]
  decide

def claim_25 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), graphGP C → ∀ I J, eliminated C I J →
      ∀ I' ⊆ I, (nbr C J I').card > I'.card

theorem refute_claim_25 : ¬ claim_25 := by
  intro h
  exact empty_strict toyParity _ _ (h _ _ _ _ toyGP _ _ toy_elim)

omit [Fintype K] in
theorem eliminated_lt (hg : graphGP C) {I : Finset (Fin k)} {J : Finset ι}
    (he : eliminated C I J) (hj : J.Nonempty) : I.card < J.card := by
  by_cases h : I.Nonempty
  · exact (eliminations_strict C hg he _ Subset.rfl h).trans_le (card_le_card (nbr_subset C J I))
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact card_pos.mpr hj

def claim_26 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), graphGP C → ∀ I (J : Finset ι), J.Nonempty → eliminated C I J →
      I.card+1 ≤ J.card

theorem prove_claim_26 : claim_26 := by
  intro K f fk ι fi di k C hg I J hj he
  exact eliminated_lt C hg he hj

def elimination_empty_combination : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), graphGP C → ∀ I J, eliminated C I J →
      I.card+1 ≤ J.card

theorem refute_elimination_empty_combination : ¬ elimination_empty_combination := by
  intro h
  have he : eliminated toyParity ∅ ∅ := by
    refine ⟨0,nz_empty.mpr rfl,?_⟩
    simp [unionN]
  have hh := h _ _ _ _ toyGP ∅ ∅ he
  simp at hh

def sysGen : Fin k ⊕ ι → Fin k → K
  | .inl i => Pi.single i 1
  | .inr j => C j

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem degree_upper (j : ι) : recover (sysGen C) (.inr j) (nz (C j)).card := by
  refine ⟨(nz (C j)).map Function.Embedding.inl,by simp,by rw [card_map],?_⟩
  have h : systematic (sysGen C) Function.Embedding.inl := fun _ => rfl
  apply supported_space _ h
  exact fun i hi => mem_map.mpr ⟨i,mem_nz.mpr hi,rfl⟩

omit [Fintype K] [DecidableEq ι] in
theorem split_dual {a : Fin k ⊕ ι → K} (h : inDual (sysGen C) a) :
    let μ := fun j => a (.inr j)
    let δ := fun i => a (.inl i)
    combine C μ = -δ ∧ (nz a).card = (nz δ).card + (nz μ).card := by
  intro μ δ
  rw [dot_check,Fintype.sum_sum_type] at h
  have he : (∑ i, a (.inl i) • sysGen C (.inl i)) = δ := by
    ext i
    simp [δ,sysGen,Pi.single_apply,mul_ite]
  rw [he] at h
  exact ⟨eq_neg_of_add_eq_zero_right h,by simp [weight_as_sum,Fintype.sum_sum_type,δ,μ]⟩

omit [Fintype K] in
theorem degree_lower (h : pyramid C) (j : ι) {r : ℕ} (hr : recover (sysGen C) (.inr j) r) :
    (nz (C j)).card ≤ r := by
  obtain ⟨T,⟨ht,hd⟩,hj⟩ := (recover_edge _).mp hr
  obtain ⟨a,_,ha,rfl⟩ := (dep_dual _).mp hd
  let μ := fun j => a (.inr j)
  let δ := fun i => a (.inl i)
  obtain ⟨he,hc⟩ := split_dual C ha
  change combine C μ = -δ at he
  change (nz a).card = (nz δ).card + (nz μ).card at hc
  have hnz := mem_nz.mp hj
  have hj' : j ∈ nz μ := mem_nz.mpr hnz
  have hsub : nz (C j) ⊆ unionN C (nz μ) := by
    intro i hi
    exact (union_mem C).mpr ⟨j,hj',mem_nz.mp hi⟩
  have hlt := eliminated_lt C ((pyramid_iff C).mp h)
    (show eliminated C (unionN C (nz μ) \ nz (combine C μ)) (nz μ) from ⟨μ,rfl,rfl⟩) ⟨j,hj'⟩
  have heq := card_sdiff_add_card_eq_card (combo_supported C μ)
  have hδ : nz (combine C μ) = nz δ := by
    ext i
    simp [he,mem_nz]
  rw [hδ] at heq hlt
  have := card_le_card hsub
  omega

def claim_27 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ j, recover (sysGen C) (.inr j) (nz (C j)).card

theorem prove_claim_27 : claim_27 := by
  intro K f fk ι fi di k C j
  exact degree_upper C j

def claim_28 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), pyramid C → ∀ j, atCost (sysGen C) (.inr j) (nz (C j)).card

theorem prove_claim_28 : claim_28 := by
  intro K f fk ι fi di k C h j
  exact ⟨degree_upper C j,fun _ => degree_lower C h j⟩

theorem avoid_intersection (s t : Finset ι) (hs : ¬s ⊆ t) (ht : ¬t ⊆ s)
    (f : ι → K) (hq : Fintype.card ι ≤ Fintype.card K) :
    ∃ c : K, c ≠ 0 ∧ ∀ i ∈ s ∩ t, c ≠ f i := by
  have ha : (s ∩ t).card < s.card :=
    card_lt_card ⟨inter_subset_left,fun h => hs (h.trans inter_subset_right)⟩
  have hb : s.card < Fintype.card ι := by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _,fun h => ht ((subset_univ _).trans h)⟩
  let D := insert 0 ((s ∩ t).image f)
  have hd : D.card < (univ : Finset K).card := by
    rw [card_univ]
    have hl : D.card ≤ ((s ∩ t).image f).card + 1 := card_insert_le _ _
    have he : ((s ∩ t).image f).card ≤ (s ∩ t).card := card_image_le
    omega
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card hd
  refine ⟨c,fun h => hc (mem_insert.mpr (.inl h)),fun i hi h => ?_⟩
  exact hc (mem_insert_of_mem (mem_image.mpr ⟨i,hi,h.symm⟩))

theorem closed_support (V : Submodule K (ι → K)) (hq : Fintype.card ι ≤ Fintype.card K)
    {x y : ι → K} (hx : x ∈ V) (hy : y ∈ V) :
    ∃ z ∈ V, nz z = nz x ∪ nz y := by
  by_cases hs : nz x ⊆ nz y
  · exact ⟨y,hy,(union_eq_right.mpr hs).symm⟩
  by_cases ht : nz y ⊆ nz x
  · exact ⟨x,hx,(union_eq_left.mpr ht).symm⟩
  obtain ⟨c,h0,hc⟩ := avoid_intersection (nz x) (nz y) hs ht (fun i => -x i/y i) hq
  refine ⟨x+c • y,V.add_mem hx (V.smul_mem c hy),?_⟩
  ext i
  rw [mem_nz,mem_union,mem_nz,mem_nz,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hb : y i = 0
  · simp [hb]
  by_cases ha : x i = 0
  · simp [ha,h0,hb]
  refine iff_of_true (fun he => ?_) (.inl ha)
  apply hc i (mem_inter.mpr ⟨mem_nz.mpr ha,mem_nz.mpr hb⟩)
  exact (eq_div_iff hb).mpr (eq_neg_of_add_eq_zero_right he)

def claim_29 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι],
    Fintype.card ι ≤ Fintype.card K → ∀ V : Submodule K (ι → K),
      ∀ x ∈ V, ∀ y ∈ V, ∃ z ∈ V, nz z = nz x ∪ nz y

theorem prove_claim_29 : claim_29 := by
  intro K f fk ι fi di hq V x hx y hy
  exact closed_support V hq hx hy

def claim_30 : Prop :=
  ∃ x y : Fin 3 → ZMod 2, (∑ i, x i) = 0 ∧ (∑ i, y i) = 0 ∧
    ¬ ∃ z : Fin 3 → ZMod 2, (∑ i, z i) = 0 ∧ nz z = nz x ∪ nz y

theorem prove_claim_30 : claim_30 := by
  refine ⟨![1,1,0],![0,1,1],by decide,by decide,?_⟩
  rintro ⟨z,hz,he⟩
  have hall (i : Fin 3) : z i = 1 := by
    have hn : z i ≠ 0 := by
      apply mem_nz.mp
      rw [he,mem_union,mem_nz,mem_nz]
      fin_cases i <;> decide
    exact (show ∀ u : ZMod 2, u ≠ 0 → u = 1 by decide) _ hn
  simp only [hall,Fin.sum_univ_three] at hz
  exact (by decide : (1:ZMod 2)+1+1 ≠ 0) hz

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem hall_extra {I : Finset (Fin k)} {J : Finset ι} (hh : strictHall C I J)
    {x : Fin k} (hx : x ∈ unionN C J) : hall C (insert x I) J := by
  intro S hs
  by_cases h0 : (S.erase x).Nonempty
  · have ht : S.erase x ⊆ I := by
      intro j hj
      obtain ⟨hn,hj'⟩ := mem_erase.mp hj
      exact (mem_insert.mp (hs hj')).resolve_left hn
    have h1 := hh _ ht h0
    have h2 := card_le_card (nbr_mono C (J := J) (erase_subset x S))
    have h3 : S.card-1 ≤ (S.erase x).card := pred_card_le_card_erase
    omega
  have he : S ⊆ {x} := by
    intro i hi
    by_contra hn
    exact h0 ⟨i,mem_erase.mpr ⟨mt mem_singleton.mpr hn,hi⟩⟩
  by_cases hn : S.Nonempty
  · exact (card_le_card he).trans ((card_singleton x).trans_le (card_pos.mpr
      (nbr_inhabited C (he.trans (singleton_subset_iff.mpr hx)) hn)))
  simp [not_nonempty_iff_eq_empty.mp hn]

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem support_in_space {J : Finset ι} {x : Fin k → K} (hx : x ∈ space C J) :
    nz x ⊆ unionN C J := by
  intro i hi
  by_contra hn
  apply mem_nz.mp hi
  obtain ⟨b,rfl⟩ := (mem_comb C).mp hx
  rw [Finset.sum_apply _ _ (fun j => b j • C j)]
  apply sum_eq_zero
  intro j hj
  have h0 := not_ne_iff.mp (show ¬C j i ≠ 0 from fun he => hn ((union_mem C).mpr ⟨j,hj,he⟩))
  simp [h0]

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem onto_projection {S : Finset (Fin k)} {T : Finset ι}
    (h : Function.Surjective (submat C S T).mulVec) (v : S → K) :
    ∃ x ∈ space C T, ∀ i : S, x i.val = v i := by
  obtain ⟨a,ha⟩ := h v
  refine ⟨∑ j : T, a j • C j.val,?_,?_⟩
  · exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (mem_space C j.property))
  intro i
  rw [Finset.sum_apply _ _ (fun j : T => a j • C j.val),← ha]
  change _ = ∑ j : T, C j.val i.val * a j
  simp only [Pi.smul_apply,smul_eq_mul,mul_comm (a _)]

omit [Fintype K] [Fintype ι] in
theorem support_point (hg : graphGP C) {I : Finset (Fin k)} {J : Finset ι}
    (hh : strictHall C I J) {x : Fin k} (hx : x ∈ unionN C J \ I) :
    ∃ z ∈ space C J, x ∈ nz z ∧ nz z ⊆ unionN C J \ I := by
  obtain ⟨hx,hni⟩ := mem_sdiff.mp hx
  obtain ⟨T,ht,hT⟩ := matched_minor C (hall_extra C hh hx)
  obtain ⟨z,hz,he⟩ := onto_projection C (hg _ _ hT).2 (fun i => if i.val = x then 1 else 0)
  have hv := space_mono C ht hz
  refine ⟨z,hv,mem_nz.mpr ?_,?_⟩
  · simpa using (he ⟨x,mem_insert_self _ _⟩).trans_ne (by simp)
  intro i hi
  refine mem_sdiff.mpr ⟨support_in_space C hv hi,fun h => mem_nz.mp hi ?_⟩
  have hn : i ≠ x := fun hh => hni (hh ▸ h)
  simpa [hn] using he ⟨i,mem_insert_of_mem h⟩

theorem assemble_support (V : Submodule K (ι → K)) (hq : Fintype.card ι ≤ Fintype.card K)
    (S : Finset ι) (h : ∀ i ∈ S, ∃ x ∈ V, i ∈ nz x ∧ nz x ⊆ S) : ∃ x ∈ V, nz x = S := by
  have aux (T : Finset ι) (ht : T ⊆ S) : ∃ x ∈ V, T ⊆ nz x ∧ nz x ⊆ S := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0,V.zero_mem,empty_subset _,by rw [nz_empty.mpr rfl];exact empty_subset _⟩
    | @insert i U _ ih =>
      obtain ⟨x,hx,hu,hx'⟩ := ih (Subset.trans (subset_insert _ _) ht)
      obtain ⟨y,hy,hi,hy'⟩ := h i (ht (mem_insert_self _ _))
      obtain ⟨z,hz,he⟩ := closed_support V hq hx hy
      refine ⟨z,hz,?_⟩
      rw [he]
      exact ⟨insert_subset (mem_union_right _ hi) (hu.trans subset_union_left),union_subset hx' hy'⟩
  obtain ⟨x,hx,h1,h2⟩ := aux S Subset.rfl
  exact ⟨x,hx,Subset.antisymm h2 h1⟩

omit [Fintype ι] in
theorem sufficient_support (hg : graphGP C) (hq : k ≤ Fintype.card K)
    {I : Finset (Fin k)} {J : Finset ι} (hh : strictHall C I J) :
    ∃ z ∈ space C J, nz z = unionN C J \ I :=
  assemble_support _ (by rwa [Fintype.card_fin]) _ (fun _ => support_point C hg hh)

theorem support_description (hg : graphGP C) (hq : k ≤ Fintype.card K) (S : Finset (Fin k)) :
    (∃ z ∈ space C univ, nz z = S) ↔
      ∃ (J : Finset ι) (I : Finset (Fin k)), strictHall C I J ∧ S = unionN C J \ I := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨μ,rfl⟩ := (mem_comb C).mp hz
    refine ⟨nz μ,unionN C (nz μ) \ nz (combine C μ),
      eliminations_strict C hg ⟨μ,rfl,rfl⟩,?_⟩
    change nz (combine C μ) = _
    ext i
    rw [mem_sdiff,mem_sdiff]
    have h := @combo_supported _ _ _ _ _ C μ i
    tauto
  rintro ⟨J,I,hh,rfl⟩
  obtain ⟨z,hz,he⟩ := sufficient_support C hg hq hh
  exact ⟨z,space_mono C (subset_univ _) hz,he⟩

def claim_31 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (n k : ℕ) (C : ι → Fin k → K), n = k + Fintype.card ι → n ≤ Fintype.card K →
    graphGP C →
    ∀ S : Finset (Fin k), (∃ z ∈ space C univ, nz z = S) ↔
      ∃ (J : Finset ι) (I : Finset (Fin k)), (∀ I₁ ⊆ I, (nbr C J I₁).card > I₁.card) ∧
          S = unionN C J \ I

theorem refute_claim_31 : ¬ claim_31 := by
  intro h
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := fun (_ : Bool) (_ : Fin 1) => (1 : ZMod 5)
  have hg : graphGP F := by
    rw [← pyramid_iff]
    intro I J hh
    rw [correct_zero]
    intro x hx he
    by_contra hn
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr (mt nz_empty.mp hn))
    have h0 := (hp.trans_le (hh _ hx)).trans_le (card_le_card (nbr_subset F _ _))
    obtain ⟨j,hj⟩ := card_pos.mp h0
    have ht := he j hj
    simp [enc,F,dotProduct] at ht
    apply hn
    funext i
    rw [Subsingleton.elim i 0]
    exact ht
  obtain ⟨J,I,hh,_⟩ := (h (ZMod 5) Bool 3 1 F (by simp) (by simp [ZMod.card]) hg (nz (F false))).mp
    ⟨F false,mem_space F (mem_univ false),rfl⟩
  exact empty_strict F I J hh

local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

def appendixC : Fin 4 → Fin 3 → ZMod 7 :=
  ![![1,0,0], ![1,0,0], ![0,1,1], ![0,1,2]]

theorem app_rows (x : Fin 3 → ZMod 7) (j : Fin 4) :
    enc appendixC x j = if j < 2 then x 0 else
      if j = 2 then x 1+x 2 else x 1+2*x 2 := by
  fin_cases j <;> norm_num [enc,dotProduct,Fin.sum_univ_three,appendixC]

theorem app_nonzero {i : Fin 3} {j : Fin 4} (h : appendixC j i ≠ 0) :
    i = 0 ↔ j < 2 := by
  exact (by decide : ∀ (i : Fin 3) (j : Fin 4), appendixC j i ≠ 0 → (i = 0 ↔ j < 2)) _ _ h

theorem appGP : graphGP appendixC := by
  rw [← pyramid_iff]
  intro I J hh
  rw [correct_zero]
  intro x hx he
  obtain ⟨f,hf,hg⟩ := (hall_match appendixC _ _).mp hh
  have zero (i : I) := (app_rows x (f i)).symm.trans (he _ (hg i).1)
  have h0 : x 0 = 0 := by
    by_contra hn
    let i : I := ⟨0,hx (mem_nz.mpr hn)⟩
    have hlt := (app_nonzero (hg i).2).mp rfl
    exact hn (by simpa [hlt] using zero i)
  have hz {u : Fin 3} (hu : u ≠ 0) (hm : u ∈ I) :
      (f ⟨u,hm⟩ = 2 ∧ x 1+x 2 = 0) ∨ (f ⟨u,hm⟩ = 3 ∧ x 1+2*x 2 = 0) := by
    let i : I := ⟨u,hm⟩
    have hlt : ¬f i < 2 := mt (app_nonzero (hg i).2).mpr hu
    have he' := zero i
    change (f i = 2 ∧ _) ∨ (f i = 3 ∧ _)
    rw [ite_eq_right hlt] at he'
    by_cases h2 : f i = 2
    · exact Or.inl ⟨h2,by simpa [h2] using he'⟩
    exact Or.inr ⟨by omega,by simpa [h2] using he'⟩
  have h1 : x 1 = 0 := by
    by_contra h1
    have hi := hx (mem_nz.mpr h1)
    have ha := hz (by decide : (1 : Fin 3) ≠ 0) hi
    have h2 : x 2 ≠ 0 := by
      intro h2
      rcases ha with ⟨_,ha⟩|⟨_,ha⟩ <;> simp [h2,h1] at ha
    have hj := hx (mem_nz.mpr h2)
    have hb := hz (by decide : (2 : Fin 3) ≠ 0) hj
    have hne : f ⟨1,hi⟩ ≠ f ⟨2,hj⟩ :=
      fun h => (by decide : (1:Fin 3) ≠ 2) (congrArg Subtype.val (hf h))
    rcases ha with ⟨he1,ha⟩|⟨he1,ha⟩ <;> rcases hb with ⟨he2,hb⟩|⟨he2,hb⟩
    · exact hne (he1.trans he2.symm)
    · exact h2 (by linear_combination hb - ha)
    · exact h2 (by linear_combination ha - hb)
    · exact hne (he1.trans he2.symm)
  have h2 : x 2 = 0 := by
    by_contra h2
    have h := hz (by decide : (2:Fin 3) ≠ 0) (hx (mem_nz.mpr h2))
    rcases h with ⟨_,h⟩|⟨_,h⟩
    · simp [h1,h2] at h
    rw [h1,zero_add] at h
    exact mul_ne_zero (by decide : (2:ZMod 7) ≠ 0) h2 h
  funext i
  fin_cases i <;> simp [h0,h1,h2]

def appI : Finset (Fin 3) := {0,1}

theorem app_strict : strictHall appendixC appI univ := by
  intro S hs hn
  have hL (h : (0:Fin 3) ∈ S) : ({0,1} : Finset (Fin 4)) ⊆ nbr appendixC univ S := by
    intro j hj
    refine (nbr_mem _).mpr ⟨mem_univ _,0,h,?_⟩
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> decide
  have hR (h : (1:Fin 3) ∈ S) : ({2,3} : Finset (Fin 4)) ⊆ nbr appendixC univ S := by
    intro j hj
    refine (nbr_mem _).mpr ⟨mem_univ _,1,h,?_⟩
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> decide
  by_cases h : appI ⊆ S
  · have ht := union_subset (hL (h (by decide))) (hR (h (by decide)))
    have hc : S.card = 2 := by rw [Subset.antisymm hs h];decide
    exact lt_of_lt_of_le (by rw [hc];decide) (card_le_card ht)
  have hh : S.card < 2 := (card_lt_card (show S ⊂ appI from ⟨hs,h⟩)).trans_eq (by decide)
  obtain ⟨i,hi⟩ := hn
  have hm := hs hi
  simp only [appI,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl
  · exact hh.trans_le ((show 2 = ({0,1} : Finset (Fin 4)).card by decide).trans_le (card_le_card (hL hi)))
  exact hh.trans_le ((show 2 = ({2,3} : Finset (Fin 4)).card by decide).trans_le (card_le_card (hR hi)))

theorem app_matching : perfect appendixC appI {1,2} := by
  let f : appI → Fin 4 := fun i => if i.val = 0 then 1 else 2
  refine ⟨⟨f,?_,?_⟩,by decide⟩
  · intro i j h
    apply Subtype.ext
    have hi := i.property
    have hj := j.property
    simp only [f,appI,mem_insert,mem_singleton] at hi hj h
    split_ifs at h <;> omega
  intro i
  have hi := i.property
  simp only [appI,mem_insert,mem_singleton] at hi
  unfold f
  rcases hi with h|h <;> rw [h] <;> decide

def claim_32 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (n k : ℕ) (C : ι → Fin k → K), n = k + Fintype.card ι → n ≤ Fintype.card K →
    graphGP C → ∀ I J, J ⊆ nbr C J I → ∀ j ∈ J, hall C I (J.erase j) →
    ∀ T ⊆ J.erase j, perfect C I T → ∀ μ : ι → K,
      (∀ l ∈ T, μ l ≠ 0) →
      let z := C j - ∑ l ∈ T, μ l • C l
      (∀ i ∈ I, z i = 0) → nz z = unionN C (insert j T) \ I

theorem prove_claim_32 : claim_32 := by
  intro K f fk ι fi di n k C _ _ hg I J _ j _ _ T ht hperf μ hm z hz
  have hnot : j ∉ T := fun h => (mem_erase.mp (ht h)).1 rfl
  let a := fun l => if l = j then (1:K) else if l ∈ T then -μ l else 0
  have ha : nz a = insert j T := by
    ext l
    rw [mem_nz,mem_insert]
    by_cases hj : l = j
    · simp [a,hj]
    by_cases hl : l ∈ T
    · simp [a,hj,hl,hm l hl]
    simp [a,hj,hl]
  have hcomb : combine C a = z := by
    rw [combine,← sum_support,ha,sum_insert hnot]
    have he : a j = 1 := by simp [a]
    rw [he,one_smul]
    dsimp [z]
    rw [sub_eq_add_neg,← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    simp [a,(mem_erase.mp (ht hl)).1,hl]
  let U := unionN C (insert j T)
  have hs : nz z ⊆ U := by
    have hh := combo_supported C a
    rw [hcomb,ha] at hh
    exact hh
  have hsI : I ⊆ U \ nz z := by
    intro i hi
    obtain ⟨g,_,hg'⟩ := hperf.1
    obtain ⟨hg1,hg2⟩ := hg' ⟨i,hi⟩
    exact mem_sdiff.mpr ⟨(union_mem _).mpr ⟨g ⟨i,hi⟩,mem_insert_of_mem hg1,hg2⟩,
      fun h => mem_nz.mp h (hz i hi)⟩
  have hel : eliminated C (U \ nz z) (insert j T) := ⟨a,ha,by rw [hcomb]⟩
  have hlt := eliminated_lt C hg hel (insert_nonempty j T)
  rw [card_insert_of_notMem hnot,← hperf.2] at hlt
  have he := eq_of_subset_of_card_le hsI (Nat.le_of_lt_succ hlt)
  change nz z = U \ I
  rw [he]
  ext i
  have h := @hs i
  simp only [mem_sdiff]
  tauto

def claim_60 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (n k : ℕ) (C : ι → Fin k → K), n = k + Fintype.card ι → n ≤ Fintype.card K →
    graphGP C → ∀ I J, J ⊆ nbr C J I → ∀ j ∈ J, hall C I (J.erase j) →
    ∀ T ⊆ J.erase j, perfect C I T → ∀ μ : ι → K,
      (∃ l ∈ T, μ l ≠ 0) →
      let z := C j - ∑ l ∈ T, μ l • C l
      (∀ i ∈ I, z i = 0) → ∀ l ∈ T, μ l ≠ 0

theorem refute_claim_60 : ¬ claim_60 := by
  intro h
  have hj : (univ : Finset (Fin 4)) ⊆ nbr appendixC univ appI := by
    intro j _
    apply (nbr_mem _).mpr
    refine ⟨mem_univ _,?_⟩
    fin_cases j
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
    exact ⟨1,by decide,by decide⟩
  let μ : Fin 4 → ZMod 7 := Pi.single 1 1
  have hz : appendixC 0 - ∑ l ∈ ({1,2} : Finset (Fin 4)), μ l • appendixC l = 0 := by
    rw [sum_pair (by decide : (1:Fin 4) ≠ 2)]
    simp [μ,appendixC]
  have hsub : ({1,2} : Finset (Fin 4)) ⊆ univ.erase (0:Fin 4) := by decide
  have hall0 : hall appendixC appI (univ.erase 0) := by
    obtain ⟨f,hf,hg⟩ := app_matching.1
    exact (hall_match _ _ _).mpr ⟨f,hf,fun i => ⟨hsub (hg i).1,(hg i).2⟩⟩
  have he := h (ZMod 7) (Fin 4) 7 3 appendixC (by simp) (by simp [ZMod.card]) appGP
    appI univ hj 0 (mem_univ _) hall0 {1,2} hsub app_matching μ
    ⟨1,by decide,by simp [μ]⟩ (by rw [hz];simp)
  exact he 2 (by decide) (by simp [μ])

def claim_33 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), Function.Injective (enc C) ↔ rk C univ = k

theorem prove_claim_33 : claim_33 := by
  intro K f fk ι fi di k C
  constructor
  · intro h
    apply le_antisymm (rk_le C _) (le_of_not_gt fun hn => ?_)
    obtain ⟨x,hx,h0⟩ := (rk_deficient C _).mp hn
    exact hx (h (funext fun i => by rw [h0 i (mem_univ _),enc,dotProduct_zero]))
  intro h x y he
  by_contra hn
  have hh := (rk_deficient C univ).mpr ⟨x-y,sub_ne_zero.mpr hn,fun i _ => by
    rw [enc,dotProduct_sub];exact sub_eq_zero.mpr (congrFun he i)⟩
  exact hh.ne h

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem range_change (φ : (Fin k → K) ≃ₗ[K] (Fin k → K)) :
    Set.range (enc (φ ∘ C)) ⊆ Set.range (enc C) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := (dotProductEquiv K (Fin k)).surjective
    ((dotProductEquiv K (Fin k) x).comp φ.toLinearMap)
  refine ⟨y,funext fun i => ?_⟩
  rw [enc,enc,dotProduct_comm,dotProduct_comm ((φ ∘ C) i)]
  exact LinearMap.congr_fun hy (C i)

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem recover_change (φ : (Fin k → K) ≃ₗ[K] (Fin k → K)) {i : ι}
    (h : recover C i r) : recover (φ ∘ C) i r := by
  obtain ⟨R,hi,hR,hv⟩ := h
  refine ⟨R,hi,hR,?_⟩
  have hh : φ (C i) ∈ Submodule.map φ.toLinearMap (space C R) := ⟨C i,hv,rfl⟩
  rw [space,Submodule.map_span,Set.image_image] at hh
  exact hh

def claim_34 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ r, info C r →
      ∃ D : ι → Fin k → K, ∃ B : Fin k ↪ ι,
        Set.range (enc D) = Set.range (enc C) ∧ systematicInfo D B r

theorem prove_claim_34 : claim_34 := by
  intro K f fk ι fi di k C r h
  obtain ⟨I,hc,hr,hi⟩ := prove_claim_3 K ι k C r h
  obtain ⟨φ,B,hs,hu⟩ := standard_basis C I hc hr
  refine ⟨φ ∘ C,B,Set.Subset.antisymm (range_change C φ) ?_,hs,fun j => ?_⟩
  · have hh := range_change (φ ∘ C) φ.symm
    rwa [show φ.symm ∘ (φ ∘ C) = C from funext fun i => φ.symm_apply_apply _] at hh
  exact recover_change C φ (hi _ (by rw [← hu];exact unit_mem B j))

def chunk (β : Fin k → Fin t) (l : Fin t) : Finset (Fin k) :=
  univ.filter fun i => β i = l

def portion (p : Fin k → K) (β : Fin k → Fin t) (l : Fin t) (i : Fin k) : K :=
  if β i = l then p i else 0

def splitCheck (p : Fin k → K) (H : Fin g → Fin k → K) (β : Fin k → Fin t) :
    Fin t ⊕ Fin g → Fin k → K := Sum.elim (portion p β) H

def baseCheck (p : Fin k → K) (H : Fin g → Fin k → K) :
    Option (Fin g) → Fin k → K := fun i => i.elim p H

omit [Fintype K] [DecidableEq ι] in
theorem sys_weight (x : Fin k → K) :
    (nz (enc (sysGen C) x)).card = (nz x).card + (nz (enc C x)).card := by
  simp only [weight_as_sum,Fintype.sum_sum_type,enc,sysGen,single_dotProduct,one_mul]

omit [Fintype K] in
theorem base_weight (p : Fin k → K) (H : Fin g → Fin k → K) (x : Fin k → K) :
    (nz (enc (sysGen (baseCheck p H)) x)).card =
      (nz x).card + (bitwt (p ⬝ᵥ x) + (nz (enc H x)).card) := by
  rw [sys_weight,weight_as_sum (enc _ _),Fintype.sum_option,weight_as_sum (enc H _)]
  rfl

omit [Fintype K] in
theorem split_weight (p : Fin k → K) (H : Fin g → Fin k → K) (β : Fin k → Fin t)
    (x : Fin k → K) :
    (nz (enc (sysGen (splitCheck p H β)) x)).card =
      (nz x).card + ((∑ l, bitwt (portion p β l ⬝ᵥ x)) + (nz (enc H x)).card) := by
  rw [sys_weight,weight_as_sum (enc _ _),Fintype.sum_sum_type,weight_as_sum (enc H _)]
  rfl

omit [Fintype K] in
theorem split_dist {p : Fin k → K} {H : Fin g → Fin k → K} (β : Fin k → Fin t)
    (hd : distAtLeast (sysGen (baseCheck p H)) (g+2)) :
    distAtLeast (sysGen (splitCheck p H β)) (g+2) := by
  intro x hx
  have hw := hd x hx
  rw [base_weight] at hw
  rw [split_weight]
  have hle : bitwt (p ⬝ᵥ x) ≤ ∑ l, bitwt (portion p β l ⬝ᵥ x) := by
    by_cases h : p ⬝ᵥ x = 0
    · rw [h,b_zero];exact Nat.zero_le _
    have hs : ∑ l, portion p β l ⬝ᵥ x = p ⬝ᵥ x := by
      rw [← sum_dotProduct]
      congr 1
      ext i
      simp [portion]
    obtain ⟨l,hl⟩ : ∃ l, portion p β l ⬝ᵥ x ≠ 0 := by
      by_contra! hn
      exact h (by rw [← hs];simp [hn])
    exact le_trans ((b_le _).trans_eq (b_ne hl).symm)
      (single_le_sum (f := fun u => bitwt (portion p β u ⬝ᵥ x)) (fun _ _ => Nat.zero_le _) (mem_univ l))
  omega

omit [Fintype K] in
theorem base_full {p : Fin k → K} {H : Fin g → Fin k → K}
    (hd : distAtLeast (sysGen (baseCheck p H)) (g+2)) (i : Fin k) :
    p i ≠ 0 ∧ ∀ l, H l i ≠ 0 := by
  let x : Fin k → K := Pi.single i 1
  have hs : nz x = {i} := by ext j;simp [mem_nz,x,Pi.single_apply]
  have hx : x ≠ 0 := fun h => by rw [h,nz_empty.mpr rfl] at hs;simp at hs
  have hw := hd x hx
  rw [base_weight,hs,card_singleton] at hw
  have hl := card_le_univ (nz (enc H x))
  rw [Fintype.card_fin] at hl
  have hb := b_le (p ⬝ᵥ x)
  have he : p ⬝ᵥ x = p i := by simp [x,dotProduct_single]
  constructor
  · intro h
    rw [he,h,b_zero] at hw
    omega
  intro l
  have hh : nz (enc H x) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];omega)
  have hz := mem_nz.mp (show l ∈ nz (enc H x) by rw [hh];exact mem_univ _)
  simpa [x,enc,dotProduct_single] using hz

omit [Fintype K] [Fintype ι] in
theorem basis_via {B : Fin k ↪ ι} (hs : systematic C B) {i : ι} (hni : i ∉ units B)
    {j : Fin k} (hn : C i j ≠ 0) (hw : (nz (C i)).card ≤ r) : recover C (B j) r := by
  let R := insert i (((nz (C i)).erase j).map B)
  have hj : j ∈ nz (C i) := mem_nz.mpr hn
  have hi : i ∉ ((nz (C i)).erase j).map B := by
    intro h
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    exact hni (unit_mem B a)
  have hne : B j ≠ i := fun h => hni (h ▸ unit_mem B j)
  refine ⟨R,by simp [R,hne],?_,?_⟩
  · rw [show R = _ from rfl,card_insert_of_notMem hi,card_map,card_erase_add_one hj]
    exact hw
  have hh : C i - C i j • C (B j) ∈ space C R := by
    apply supported_space C hs
    intro a ha
    have he : a ≠ j := by
      intro h
      subst a
      simp [hs j] at ha
    have hn' : C i a ≠ 0 := by simpa [hs j,he] using ha
    exact mem_insert_of_mem (mem_map.mpr ⟨a,mem_erase.mpr ⟨he,mem_nz.mpr hn'⟩,rfl⟩)
  apply (Submodule.smul_mem_iff _ hn).mp
  have h' := Submodule.sub_mem _ (mem_space C (show i ∈ R from mem_insert_self _ _)) hh
  rwa [sub_sub_cancel] at h'

def claim_35 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ (B : Fin k ↪ ι) r d,
    canonical C B r d → systematicInfo C B r ∧ info C r

theorem prove_claim_35 : claim_35 := by
  rintro K f fk ι fi di k C B r d ⟨hs,L,H,hpart,_,_,hw,_,hcov,_⟩
  have h : systematicInfo C B r := by
    refine ⟨hs,fun j => ?_⟩
    have hj : j ∈ L.biUnion (fun i => nz (C i)) := by rw [hcov];exact mem_univ _
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hj
    exact basis_via C hs (disjoint_left.mp hpart.1.symm hi) (mem_nz.mp hn) (hw i hi).le
  exact ⟨h,sys_info C h⟩

omit [Fintype K] in
theorem split_info {p : Fin k → K} {H : Fin g → Fin k → K} {β : Fin k → Fin t}
    (hd : distAtLeast (sysGen (baseCheck p H)) (g+2))
    (hs : ∀ l, (chunk β l).card ≤ r) :
    systematicInfo (sysGen (splitCheck p H β)) Function.Embedding.inl r ∧
    ∀ i, recover (sysGen (splitCheck p H β)) (.inr (.inl i)) r := by
  let F := splitCheck p H β
  have hu : systematic (sysGen F) Function.Embedding.inl := fun _ => rfl
  have hl (l : Fin t) : (nz (F (.inl l))).card ≤ r := by
    apply (card_le_card _).trans (hs l)
    intro j hj
    rw [chunk,mem_filter]
    have hn := mem_nz.mp hj
    change (if β j = l then p j else 0) ≠ 0 at hn
    exact ⟨mem_univ _,by split at hn <;> simp_all⟩
  constructor
  · refine ⟨hu,fun j => ?_⟩
    apply basis_via (sysGen F) hu (i := .inr (.inl (β j))) (by simp [units]) _ (hl (β j))
    change portion p β (β j) j ≠ 0
    simpa [portion] using (base_full hd j).1
  intro i
  obtain ⟨R,hni,hr,h⟩ := degree_upper F (.inl i)
  exact ⟨R,hni,hr.trans (hl i),h⟩

def claim_36 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k r t g : ℕ) (p : Fin k → K)
    (H : Fin g → Fin k → K) (β : Fin k → Fin t),
    0 < k → 0 < r → t = k ⌈/⌉ r → (∀ l, (chunk β l).card ≤ r) →
    isCode (sysGen (baseCheck p H)) (g+2) →
    let F := sysGen (splitCheck p H β)
    Fintype.card (Fin k ⊕ (Fin t ⊕ Fin g)) - k = k ⌈/⌉ r + (g+2) - 2 ∧
    (nz p).card = k ∧ isCode F (g+2) ∧ exactDist F (g+2) ∧
    systematicInfo F Function.Embedding.inl r ∧ (∀ l, recover F (.inr (.inl l)) r) ∧
    ∀ i, recover F (.inr (.inr i)) k

theorem prove_claim_36 : claim_36 := by
  intro K f fk k r t g p H β hk hr ht hs hc F
  have h := hc.2.2.2
  have he : Fintype.card (Fin k ⊕ (Fin t ⊕ Fin g)) = k+t+g := by simp [add_assoc]
  have hd := split_dist β h
  have hcd : isCode F (g+2) := ⟨hk,by omega,full_of_dist F (by omega) hd,hd⟩
  obtain ⟨hi,hl⟩ := split_info h hs
  have hw : nz p = univ := eq_univ_of_forall fun i => mem_nz.mpr (base_full h i).1
  exact ⟨by omega,by rw [hw,card_univ,Fintype.card_fin],hcd,
    tight_dist F hcd (sys_info F hi) hr (by unfold optimalLen;omega),
    hi,hl,fun i => (prove_claim_2 _ _ _ F _ (by omega) hcd _).2⟩

def shapeMatch (G : ι → Finset (Fin k)) (I : Finset (Fin k)) (J : Finset ι) : Prop :=
  ∃ f : I → ι, Function.Injective f ∧ ∀ i, f i ∈ J ∧ i.val ∈ G (f i)

def goodOn (G : ι → Finset (Fin k)) (C : ι → Fin k → K) (Y : Finset ι) : Prop :=
  ∀ I J, J ⊆ Y → shapeMatch G I J → corrects C I J

omit [Fintype ι] in
theorem reduce_match (G : ι → Finset (Fin k)) (I : Finset (Fin k)) (J : Finset ι)
    (j : ι) (h : shapeMatch G I J) :
    shapeMatch G I (J.erase j) ∨
    ∃ i ∈ I, i ∈ G j ∧ shapeMatch G (I.erase i) (J.erase j) := by
  obtain ⟨f,hf,h⟩ := h
  by_cases he : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := he
    let e : I.erase i.val → I := fun a => ⟨a.val,(mem_erase.mp a.property).2⟩
    refine Or.inr ⟨i.val,i.property,(h i).2,f ∘ e,?_,?_⟩
    · exact hf.comp (fun _ _ hv => Subtype.ext (congrArg (fun u : I => u.val) hv))
    exact fun a => ⟨mem_erase.mpr ⟨fun hh => (mem_erase.mp a.property).1
      (congrArg Subtype.val (hf hh)),(h (e a)).1⟩,(h (e a)).2⟩
  exact Or.inl ⟨f,hf,fun i => ⟨mem_erase.mpr ⟨fun h => he ⟨i,h⟩,(h i).1⟩,(h i).2⟩⟩

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem first_pivot {I : Finset (Fin k)} {J : Finset ι} {i : Fin k}
    (h : corrects C (I.erase i) J) {x : Fin k → K} (hx : nz x ⊆ I)
    (hx0 : ∀ j ∈ J, enc C x j = 0) (hn : x ≠ 0) : x i ≠ 0 := by
  intro h0
  exact hn ((correct_zero C _ _).mp h x (fun a ha => mem_erase.mpr
    ⟨fun he => mem_nz.mp ha (he.symm ▸ h0),hx ha⟩) hx0)

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem one_pivot {I : Finset (Fin k)} {J : Finset ι} {i : Fin k}
    (h : corrects C (I.erase i) J) {x : Fin k → K} (hx : nz x ⊆ I)
    (hx0 : ∀ j ∈ J, enc C x j = 0) {v : Fin k → K} (hn : v ⬝ᵥ x ≠ 0)
    {y : Fin k → K} (hy : nz y ⊆ I) (hy0 : ∀ j ∈ J, enc C y j = 0)
    (hz : v ⬝ᵥ y = 0) : y = 0 := by
  have hx' : x ≠ 0 := by intro h0;rw [h0,dotProduct_zero] at hn;contradiction
  have hi := first_pivot C h hx hx0 hx'
  let c := y i / x i
  have he : y - c • x = 0 := by
    apply (correct_zero C _ _).mp h
    · intro a ha
      rw [mem_erase]
      constructor
      · intro he
        subst a
        exact mem_nz.mp ha (by simp [c,hi])
      by_contra hn
      have x0 := not_ne_iff.mp (mt mem_nz.mpr (mt (fun h => hx (x := a) h) hn))
      have y0 := not_ne_iff.mp (mt mem_nz.mpr (mt (fun h => hy (x := a) h) hn))
      exact mem_nz.mp ha (by simp [x0,y0])
    intro j hj
    rw [enc,dotProduct_sub,dotProduct_smul]
    change enc C y j - c • enc C x j = 0
    rw [hy0 _ hj,hx0 _ hj,smul_zero,sub_zero]
  have hdot := congrArg (fun z => v ⬝ᵥ z) he
  simp only [dotProduct_sub,dotProduct_smul,hz,dotProduct_zero,smul_eq_mul,zero_sub,
    neg_eq_zero,mul_eq_zero,hn,or_false] at hdot
  rwa [hdot,zero_smul,sub_zero] at he

def maskRows (T : Finset (Fin k)) (x : Fin k → K) (i : Fin k) : K :=
  if i ∈ T then x i else 0

omit [Fintype K] in
theorem mask_dot (T : Finset (Fin k)) (x y : Fin k → K) :
    maskRows T x ⬝ᵥ y = maskRows T y ⬝ᵥ x := by
  simp only [maskRows,dotProduct,ite_mul,zero_mul]
  simp only [mul_comm]

theorem graph_extension (G : ι → Finset (Fin k)) (Y : Finset ι) (j : ι)
    (hq : 2^(k+Fintype.card ι) < Fintype.card K) (hg : goodOn G C Y) :
    ∃ v : Fin k → K, nz v ⊆ G j ∧ goodOn G (Function.update C j v) (insert j Y) := by
  let D := (univ : Finset (Finset (Fin k) × Finset ι)).filter (fun s =>
    s.2 ⊆ Y ∧ (∃ i ∈ s.1, i ∈ G j ∧ shapeMatch G (s.1.erase i) s.2) ∧ ¬corrects C s.1 s.2)
  have hD : D.card < Fintype.card K := by
    apply lt_of_le_of_lt (card_le_univ _)
    rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_finset,Fintype.card_fin,← pow_add]
    exact hq
  have ex (s) (hs : s ∈ D) :
      ∃ x : Fin k → K, nz x ⊆ s.1 ∧ (∀ a ∈ s.2, enc C x a = 0) ∧ maskRows (G j) x ≠ 0 := by
    obtain ⟨hY,⟨i,_,hi,hm⟩,hc⟩ := (mem_filter.mp hs).2
    rw [correct_zero] at hc
    push Not at hc
    obtain ⟨x,hx,he,hne⟩ := hc
    have hh := first_pivot C (hg _ _ hY hm) hx he hne
    exact ⟨x,hx,he,fun hn => hh (by simpa [maskRows,hi] using congrFun hn i)⟩
  choose! x hx he hne using ex
  let f := fun s => dotProductEquiv K (Fin k) (maskRows (G j) (x s))
  have hf (s) (hs : s ∈ D) : f s ≠ 0 :=
    fun h => hne s hs ((dotProductEquiv K (Fin k)).map_eq_zero_iff.mp h)
  obtain ⟨v,hv⟩ := avoid_zeros D f hf hD
  let w := maskRows (G j) v
  refine ⟨w,?_,?_⟩
  · intro i hi
    by_contra hn
    exact mem_nz.mp hi (by simp [w,maskRows,hn])
  intro I J hJ hm
  rw [correct_zero]
  intro y hy hy0
  have ha : J.erase j ⊆ Y := by
    intro u hu
    obtain ⟨hn,h⟩ := mem_erase.mp hu
    exact (mem_insert.mp (hJ h)).resolve_left hn
  have hb (u) (hu : u ∈ J.erase j) : enc C y u = 0 := by
    obtain ⟨hn,h⟩ := mem_erase.mp hu
    simpa only [enc,Function.update_of_ne hn] using hy0 u h
  by_cases hc : corrects C I (J.erase j)
  · exact (correct_zero C _ _).mp hc y hy hb
  have hj : j ∈ J := by
    by_contra hn
    rw [erase_eq_of_notMem hn] at ha hc
    exact hc (hg _ _ ha hm)
  rcases reduce_match G _ _ j hm with hm'|⟨i,hi,hij,hmi⟩
  · exact (hc (hg _ _ ha hm')).elim
  have hs : (I,J.erase j) ∈ D := mem_filter.mpr
    ⟨mem_univ _,ha,⟨i,hi,hij,hmi⟩,hc⟩
  have hw : w ⬝ᵥ x (I,J.erase j) ≠ 0 := by
    rw [show w = _ from rfl,mask_dot]
    exact hv _ hs
  exact one_pivot C (hg _ _ ha hmi) (hx _ hs) (he _ hs) hw hy hb
    (by simpa only [enc,Function.update_self] using hy0 j hj)

theorem matrix_with_shape (G : ι → Finset (Fin k)) (hq : 2^(k+Fintype.card ι) < Fintype.card K) :
    ∃ C : ι → Fin k → K, (∀ j, nz (C j) = G j) ∧ pyramid C ∧ graphGP C := by
  have build (Y : Finset ι) : ∃ C : ι → Fin k → K, goodOn G C Y ∧ ∀ j ∈ Y, nz (C j) ⊆ G j := by
    induction Y using Finset.induction_on with
    | empty =>
      refine ⟨0,?_,by simp⟩
      rintro I J hJ ⟨f,_,hf⟩ x y hx _
      funext i
      apply hx
      exact fun hi => notMem_empty _ (hJ (hf ⟨i,hi⟩).1)
    | @insert j Y _ ih =>
      obtain ⟨C,hg,hs⟩ := ih
      obtain ⟨v,hv,hh⟩ := graph_extension C G Y j hq hg
      refine ⟨Function.update C j v,hh,?_⟩
      intro a ha
      by_cases he : a = j
      · rw [he,Function.update_self]
        exact hv
      rw [Function.update_of_ne he]
      exact hs _ ((mem_insert.mp ha).resolve_left he)
  obtain ⟨C,hgood,hsub⟩ := build univ
  have hp : pyramid C := by
    intro I J h
    obtain ⟨f,hi,hf⟩ := (hall_match C _ _).mp h
    exact hgood I J (subset_univ _) ⟨f,hi,fun a =>
      ⟨(hf a).1,hsub _ (mem_univ _) (mem_nz.mpr (hf a).2)⟩⟩
  refine ⟨C,fun j => Subset.antisymm (hsub j (mem_univ _)) ?_,hp,(pyramid_iff C).mp hp⟩
  intro i hi
  have hm : shapeMatch G {i} {j} := by
    refine ⟨fun _ => j,?_,fun a => ⟨mem_singleton_self _,?_⟩⟩
    · intro x y _
      exact Subtype.ext ((mem_singleton.mp x.property).trans (mem_singleton.mp y.property).symm)
    rwa [mem_singleton.mp a.property]
  have h := hgood _ _ (subset_univ _) hm
  rw [mem_nz]
  intro hn
  have he : (Pi.single i 1 : Fin k → K) = 0 := by
    refine (correct_zero C _ _).mp h _ ?_ ?_
    · intro l hl
      by_contra hne
      exact mem_nz.mp hl (by simp [mt mem_singleton.mpr hne])
    intro l hl
    rw [mem_singleton.mp hl,enc,dotProduct_single,hn,zero_mul]
  simpa using congrFun he i

def claim_37 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) (G : ι → Finset (Fin k)),
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Fintype K], N < Fintype.card K →
      ∃ C : ι → Fin k → K, (∀ j, nz (C j) = G j) ∧ graphGP C ∧
      (∀ I J, corrects C I J ↔ hall C I J)

theorem prove_claim_37 : claim_37 := by
  intro ι fi di k G
  refine ⟨2^(k+Fintype.card ι),?_⟩
  intro K f fk h
  obtain ⟨C,hs,hp,hg⟩ := matrix_with_shape G h
  exact ⟨C,hs,hg,fun I J => ⟨correct_hall C,hp I J⟩⟩

omit [Fintype K] in
theorem all_entry_mds (h : pyramid C) (hf : ∀ j, nz (C j) = univ) :
    distAtLeast (sysGen C) (Fintype.card ι + 1) := by
  intro x hx
  rw [sys_weight]
  by_contra! hu
  let J := (nz (enc C x))ᶜ
  have hc : (nz x).card ≤ J.card := by
    rw [show J = _ from rfl,card_compl]
    omega
  have hh : hall C (nz x) J := by
    intro S hs
    by_cases hn : S.Nonempty
    · obtain ⟨i,hi⟩ := hn
      have he : nbr C J S = J := by
        apply Subset.antisymm (nbr_subset C _ _)
        intro j hj
        exact (nbr_mem C).mpr ⟨hj,i,hi,mem_nz.mp (by rw [hf];exact mem_univ _)⟩
      rw [he]
      exact (card_le_card hs).trans hc
    simp [not_nonempty_iff_eq_empty.mp hn]
  apply hx
  apply (correct_zero C _ _).mp (h _ _ hh) x Subset.rfl
  intro j hj
  exact not_ne_iff.mp (fun h0 => mem_compl.mp hj (mem_nz.mpr h0))

theorem make_chunks (k r : ℕ) (hr : 0 < r) :
    ∃ β : Fin k → Fin (k ⌈/⌉ r), ∀ l, (chunk β l).card ≤ r := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (Fin (k ⌈/⌉ r) × Fin r) by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      exact (ceil_le hr).mp le_rfl)
  let β := fun i => (f i).1
  refine ⟨β,fun l => ?_⟩
  have he (i : chunk β l) : (f i).1 = l := (mem_filter.mp i.property).2
  have hi : Function.Injective (fun i : chunk β l => (f i).2) := by
    intro i j h
    exact Subtype.ext (f.injective (Prod.ext ((he i).trans (he j).symm) h))
  simpa using Fintype.card_le_of_injective _ hi

def claim_38 : Prop :=
  ∀ (k r d : ℕ), 0 < k → 0 < r → 2 ≤ d → ∃ N : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    N < Fintype.card K →
      ∃ (p : Fin k → K) (H : Fin (d-2) → Fin k → K) (β : Fin k → Fin (k ⌈/⌉ r)),
        (∀ l, (chunk β l).card ≤ r) ∧ isCode (sysGen (baseCheck p H)) d ∧
        let F := sysGen (splitCheck p H β)
        isCode F d ∧ exactDist F d ∧ systematicInfo F Function.Embedding.inl r ∧
        optimalLen (Fintype.card (Fin k ⊕ (Fin (k ⌈/⌉ r) ⊕ Fin (d-2)))) k r d

theorem prove_claim_38 : claim_38 := by
  intro k r d hk hr hd
  let G := fun _ : Option (Fin (d-2)) => (univ : Finset (Fin k))
  refine ⟨2^(k+Fintype.card (Option (Fin (d-2)))),?_⟩
  intro K f fk hq
  obtain ⟨C,hs,hp,_⟩ := matrix_with_shape G hq
  have hm := all_entry_mds C hp hs
  let H := fun j => C (some j)
  have he : C = baseCheck (C none) H := by ext i;cases i <;> rfl
  have hcd : isCode (sysGen (baseCheck (C none) H)) d := by
    rw [← he]
    rw [Fintype.card_option,Fintype.card_fin,show d-2+1+1=d by omega] at hm
    exact ⟨hk,by omega,full_of_dist _ (by omega) hm,hm⟩
  obtain ⟨β,hβ⟩ := make_chunks k r hr
  have h' := prove_claim_36 K k r _ _ (C none) H β hk hr rfl hβ
    (by rwa [Nat.sub_add_cancel hd])
  rw [Nat.sub_add_cancel hd] at h'
  obtain ⟨_,_,hc,he,hi,_⟩ := h'
  exact ⟨C none,H,β,hβ,hcd,hc,he,hi,by simp [optimalLen];omega⟩

def fiveCols : Fin 5 → Fin 2 → ZMod 7 :=
  ![![1,0], ![0,1], ![1,0], ![0,1], ![2,2]]

def fiveUnits : Fin 2 ↪ Fin 5 := Fin.castLEEmb (by decide)

theorem five_code : isCode fiveCols 3 := by
  have hd : distAtLeast fiveCols 3 := by
    intro x hx
    have he : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (by ext i;fin_cases i <;> simp [h])
    rw [weight_as_sum]
    simp [Fin.sum_univ_succ,enc,dotProduct,fiveCols]
    rcases he with h|h
    · by_cases hz : x 1 = 0
      · simp [hz,b_zero,b_ne h,b_ne (mul_ne_zero (by decide : (2:ZMod 7) ≠ 0) h)]
      rw [b_ne h,b_ne hz]
      omega
    by_cases hz : x 0 = 0
    · simp [hz,b_zero,b_ne h,b_ne (mul_ne_zero (by decide : (2:ZMod 7) ≠ 0) h)]
    rw [b_ne h,b_ne hz]
    omega
  exact ⟨by decide,by decide,full_of_dist _ (by decide) hd,hd⟩

theorem five_short : (univ.erase (4:Fin 5)) ⊆ shortSet fiveCols 1 := by
  intro i hi
  have hn := (mem_erase.mp hi).1
  obtain ⟨j,hj,he⟩ : ∃ j, i ≠ j ∧ fiveCols i = fiveCols j := by
    exact (by decide : ∀ i : Fin 5, i ≠ 4 → ∃ j, i ≠ j ∧ fiveCols i = fiveCols j) i hn
  apply (mem_short _).mpr
  exact ⟨{j},by simp [hj],by simp,he.symm ▸ mem_space fiveCols (mem_singleton_self j)⟩

theorem five_system : systematicInfo fiveCols fiveUnits 1 := by
  constructor
  · intro j
    ext i
    fin_cases j <;> fin_cases i <;> rfl
  intro i
  exact (mem_short _).mp (five_short (by fin_cases i <;> decide))

def claim_39 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r : ℕ, isCode C d →
    smallParams k r d (Fintype.card ι) → ∀ B, systematicInfo C B r →
    ∀ i ∈ (shortSet C r)ᶜ, ∀ l, atCost C i l →
      ∃ L : Finset ι, i ∉ L ∧ L.card = l ∧ C i = ∑ j ∈ L, C j

theorem refute_claim_39 : ¬ claim_39 := by
  intro h
  have hp : smallParams 2 1 3 (Fintype.card (Fin 5)) := by
    simp [smallParams,structural]
  have hi := sys_info _ five_system
  have he : (univ.erase (4:Fin 5)) = shortSet fiveCols 1 := by
    apply eq_of_subset_of_card_le five_short
    rw [(count_edges _ five_code hi hp).2.1]
    decide
  have hn : (4:Fin 5) ∉ shortSet fiveCols 1 := by rw [← he];exact notMem_erase _ _
  have hc : atCost fiveCols 4 2 := by
    refine ⟨(prove_claim_2 _ _ _ _ _ (by decide : 2 ≤ 3) five_code 4).2,?_⟩
    rintro s ⟨R,hno,hc,hr⟩
    exact (show 2 = parityFloor 2 1 3 by rfl).trans_le
      ((outside_cost fiveCols five_code hi hp hn hno hr).trans hc)
  obtain ⟨L,h4,hl,hs⟩ := h _ _ _ _ 3 1 five_code hp _ five_system 4 (mem_compl.mpr hn) 2 hc
  have hd := congrArg (fun x : Fin 2 → ZMod 7 => x ⬝ᵥ 1) hs
  have h1 (j : Fin 5) (hj : j ∈ L) : fiveCols j ⬝ᵥ 1 = 1 :=
    (by decide : ∀ j : Fin 5, j ≠ 4 → fiveCols j ⬝ᵥ 1 = 1) _ (fun hh => h4 (hh ▸ hj))
  change fiveCols 4 ⬝ᵥ 1 = (∑ j ∈ L, fiveCols j) ⬝ᵥ 1 at hd
  rw [sum_dotProduct,sum_congr rfl h1,sum_const,hl] at hd
  exact (by decide : fiveCols 4 ⬝ᵥ 1 ≠ (2:ℕ) • (1:ZMod 7)) hd

noncomputable def baseRow (B : Fin k ↪ ι) (p : ι) : Finset ι :=
  insert p ((nz (C p)).image B)

noncomputable def rowOf (B : Fin k ↪ ι) (r : ℕ) (p : ι) : Finset ι :=
  baseRow C B p ∪ (shortSet C r)ᶜ

def claim_12 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r : ℕ, isCode C d → exactDist C d →
    smallParams k r d (Fintype.card ι) → ∀ B, systematicInfo C B r →
    let C' := light C B r
    let C'' := (shortSet C r)ᶜ
    ∀ i ∈ C'', ∀ L : Finset ι, i ∉ L → C i = ∑ l ∈ L, C l →
      atCost C i L.card → ∀ p ∈ C',
      let R := insert p ((nz (C p)).image B) ∪ C''
      r ≤ (R ∩ L).card

theorem prove_claim_12 : claim_12 := by
  intro K f fk ι fi di k C d r hc _ hp B hs _ _ i hui L hn hr _ p hl R
  have hrec : C i ∈ space C L := by
    rw [hr]
    exact Submodule.sum_mem _ (fun l h => mem_space C h)
  have ht : baseRow C B p ∈ edges C r := by
    obtain ⟨T,he,hit⟩ := (recover_edge C).mp ((mem_short C).mp (mem_sdiff.mp hl).1)
    have ht := (mem_edges C).mpr he
    suffices baseRow C B p = T by rwa [this]
    ext x
    rw [baseRow,mem_insert]
    constructor
    · rintro (rfl|hx)
      · exact hit
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (local_support C hs hc hp ht hl hit j).mp (mem_nz.mp hj)
    intro hx
    by_cases h : x = p
    · exact Or.inl h
    obtain ⟨j,_,rfl⟩ := mem_image.mp (single_parity C hs hc hp ht hl hit (mem_erase.mpr ⟨h,hx⟩))
    exact Or.inr (mem_image.mpr ⟨j,mem_nz.mpr ((local_support C hs hc hp ht hl hit j).mpr hx),rfl⟩)
  rw [inter_comm]
  exact row_need C hc (sys_info C hs) hp ht (mem_union_right _ hui) hn hrec

theorem row_shape {B : Fin k ↪ ι} {d r : ℕ} (hs : systematicInfo C B r)
    (hc : isCode C d) (hp : smallParams k r d (Fintype.card ι)) {p : ι} (hl : p ∈ light C B r) :
    (rowOf C B r p).card + 1 = r+d ∧
    (∀ i, i ∈ rowOf C B r p ↔ ∃ x, nz x ⊆ nz (C p) ∧ enc C x i ≠ 0) := by
  have hw := local_weight C hs hc hp hl
  have hp' := mem_sdiff.mp hl
  have hu : (nz (C p)).image B ⊆ units B := image_mono B (subset_univ _)
  have hne : p ∉ (nz (C p)).image B := fun h => hp'.2 (hu h)
  have hd : Disjoint (baseRow C B p) (shortSet C r)ᶜ :=
    disjoint_left.mpr fun _ h hn => mem_compl.mp hn
      (insert_subset hp'.1 (hu.trans (units_subset C hs)) h)
  have hy (j) (hj : j ∈ nz (C p)) :
      nz (enc C (Pi.single j 1)) = {B j,p} ∪ (shortSet C r)ᶜ := by
    obtain ⟨i,hi,hn,he,_⟩ := weight_witness C hs hc hp j
    have hh := (local_cover C hs hc hp j).unique ⟨hi,hn⟩ ⟨hl,mem_nz.mp hj⟩
    rwa [hh] at he
  constructor
  · rw [rowOf,card_union_of_disjoint hd,baseRow,card_insert_of_notMem hne,
      card_image_of_injective _ B.injective,hw,(count_edges C hc (sys_info C hs) hp).2.2.2]
    have := (count_edges C hc (sys_info C hs) hp).2.2.1
    omega
  intro i
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := card_pos.mp (hp.1.1.trans_eq hw.symm)
    obtain ⟨u,hm,he⟩ : ∃ u ∈ nz (C p), i ∈ {B u,p} ∪ (shortSet C r)ᶜ := by
      rcases mem_union.mp hi with h|h
      · rcases mem_insert.mp h with h|h
        · exact ⟨j,hj,by simp [h]⟩
        obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact ⟨a,ha,by simp⟩
      exact ⟨j,hj,mem_union_right _ h⟩
    refine ⟨Pi.single u 1,?_,mem_nz.mp (by rw [hy u hm];exact he)⟩
    intro a ha
    have hh : a = u := by simpa [mem_nz] using ha
    rwa [hh]
  rintro ⟨x,hx,hne⟩
  by_contra hn
  apply hne
  rw [enc,dot_support]
  apply sum_eq_zero
  intro j hj
  have hh : i ∉ nz (enc C (Pi.single j 1)) := by
    rw [hy j (hx hj)]
    intro h
    apply hn
    rcases mem_union.mp h with h|h
    · apply mem_union_left
      rcases mem_insert.mp h with h|h
      · rw [h]
        exact mem_insert_of_mem (mem_image.mpr ⟨j,hx hj,rfl⟩)
      rw [mem_singleton.mp h]
      exact mem_insert_self _ _
    exact mem_union_right _ h
  have hz : C i j = 0 := by simpa [mem_nz,enc,dotProduct_single] using hh
  rw [hz,zero_mul]

def claim_40 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r : ℕ, isCode C d →
    smallParams k r d (Fintype.card ι) → ∀ B, systematicInfo C B r → ∀ p ∈ light C B r,
    let S := nz (C p)
    let R := rowOf C B r p
    R.card + 1 = r+d ∧ (∀ i, i ∈ R ↔ ∃ x, nz x ⊆ S ∧ enc C x i ≠ 0) ∧
    (submat C S R).rank = r ∧ (∀ x, nz x ⊆ S → x ≠ 0 → d ≤ (nz (enc C x)).card) ∧
    ∀ T ⊆ R, T.card = r → Function.Bijective (submat C S T).mulVec

theorem prove_claim_40 : claim_40 := by
  intro K f fk ι fi di k C d r hc hp B hs p hl S R
  obtain ⟨hr,he⟩ := row_shape C hs hc hp hl
  have hw : S.card = r := local_weight C hs hc hp hl
  have hh (T : Finset ι) (ht : T ⊆ R) (hle : r ≤ T.card) : corrects C S T := by
    rw [correct_zero]
    intro x hx hx0
    by_contra hn
    have hu : nz (enc C x) ⊆ R \ T := by
      intro i hi
      have hne := mem_nz.mp hi
      exact mem_sdiff.mpr ⟨(he i).mpr ⟨x,hx,hne⟩,fun hm => hne (hx0 i hm)⟩
    have hc' := (hc.2.2.2 x hn).trans (card_le_card hu)
    rw [card_sdiff_of_subset ht] at hc'
    change R.card+1 = r+d at hr
    have := hc.2.1
    omega
  change R.card+1 = r+d at hr
  have hd := hc.2.1
  exact ⟨hr,he,((correct_rank C _ _).mp (hh R Subset.rfl (by omega))).trans hw,
    fun x _ => hc.2.2.2 x,fun T ht h =>
      (square_minor C (hw.trans h.symm)).mp (hh T ht h.ge)⟩

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem independent_rank (S : Finset ι) :
    LinearIndependent K (fun i : S => C i.val) ↔ rk C S = S.card := by
  rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_coe,rk,space,Set.image_eq_range,Set.finrank]
  exact eq_comm

omit [Fintype K] in
theorem core_columns {L : Submodule K (ι → K)} (h : Set.range (enc C) = (orth L : Set _))
    (S : Finset ι) : core L S ↔ LinearIndependent K (fun i : S => C i.val) := by
  have ha (a : ι → K) : a ∈ L ↔ (∑ i, a i • C i) = 0 := by
    rw [orth_orth,← dot_check,inDual]
    constructor
    · exact fun hh x => hh _ (show enc C x ∈ (orth L : Set _) from by rw [← h];exact ⟨x,rfl⟩)
    intro hh y hy
    have hy' : y ∈ Set.range (enc C) := by rw [h];exact hy
    obtain ⟨x,rfl⟩ := hy'
    exact hh x
  constructor
  · intro hc
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let a : ι → K := fun j => if hj : j ∈ S then g ⟨j,hj⟩ else 0
    have hs : nz a ⊆ S := by
      intro j hj
      by_contra hn
      exact mem_nz.mp hj (by simp [a,hn])
    have he : a ∈ L := by
      rw [ha,← sum_subset (subset_univ S) (fun j _ hj => by simp [a,hj]),
        ← S.sum_attach (fun j => a j • C j)]
      change (∑ j : S, a j • C j) = 0
      simpa [a] using hg
    simpa [a] using congrFun (hc a he hs) i.val
  intro hl a hm hs
  have he := (ha a).mp hm
  rw [← sum_subset (subset_univ S) (fun i _ hn => by
    have hh : a i = 0 := not_ne_iff.mp fun ha => hn (hs (mem_nz.mpr ha))
    simp [hh]),← S.sum_attach (fun i => a i • C i)] at he
  have hz := Fintype.linearIndependent_iff.mp hl (fun i => a i.val) he
  funext i
  by_cases hI : i ∈ S
  · exact hz ⟨i,hI⟩
  exact not_ne_iff.mp fun hh => hI (hs (mem_nz.mpr hh))

omit [Fintype K] in
theorem information_extension {L : Submodule K (ι → K)} (h : Set.range (enc C) = (orth L : Set _))
    (hf : rk C univ = k) (S : Finset ι) :
    core L S ↔ ∃ U : Finset ι, S ⊆ U ∧ U.card = k ∧ rk C U = k := by
  rw [core_columns C h,independent_rank]
  constructor
  · intro he
    obtain ⟨U,hu,_,hr,hc⟩ := extend_rk C (subset_univ S) (rk_le C _) hf.ge
    exact ⟨U,hu,by omega,hr⟩
  rintro ⟨U,hu,hc,hr⟩
  have h1 := rk_growth C hu
  have h2 := rk_card C S
  omega

def claim_41 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Submodule K (ι → K)) (m : ℕ) (C : ι → Fin m → K),
    Set.range (enc C) = (orth L : Set _) → rk C univ = m →
    ∀ (k : ℕ) (S : Finset ι), S.card = k → (printCore L S ↔ LinearIndependent K (fun i : S => C i.val)) ∧
      (printCore L S ↔ ∃ U : Finset ι, S ⊆ U ∧ U.card = m ∧ rk C U = m)

theorem refute_claim_41 : ¬ claim_41 := by
  intro h
  let F := fun _ : Fin 1 => (Pi.single (0 : Fin 1) 1 : Fin 1 → ZMod 2)
  let L : Submodule (ZMod 2) (Fin 1 → ZMod 2) := ⊥
  have he (x : Fin 1 → ZMod 2) : enc F x = x := by
    ext i
    rw [Subsingleton.elim i 0]
    simp [enc,F,single_dotProduct]
  have hg : Set.range (enc F) = (orth L : Set _) := by
    ext x
    exact iff_of_true ⟨x,he x⟩ (by
      intro a ha
      rw [show a = 0 from (Submodule.mem_bot _).mp ha,zero_dotProduct])
  have hf := (prove_claim_33 _ _ _ F).mp (fun x y hxy => (he x).symm.trans (hxy.trans (he y)))
  have hI : LinearIndependent (ZMod 2) (fun i : (univ : Finset (Fin 1)) => F i.val) :=
    (independent_rank F _).mpr (by simpa using hf)
  exact no_printed L univ ((h _ _ L _ F hg hf 1 univ (by simp)).1.mpr hI)

def uncut (r l : ℕ) (S T : ℕ → Finset ι) : Prop :=
  S 0 = ∅ ∧ ∀ i < l, rk C (S i)+2 ≤ k ∧ edge C r (T i) ∧
    (∃ j ∈ T i, j ∉ S i) ∧ S (i+1) = S i ∪ T i ∧ rk C (S (i+1)) < k

noncomputable def jump (S : ℕ → Finset ι) (i : ℕ) := rk C (S (i+1)) - rk C (S i)
def added (S : ℕ → Finset ι) (i : ℕ) := (S (i+1)).card - (S i).card

omit [Fintype K] [Fintype ι] in
theorem uncut_totals {l : ℕ} {S T : ℕ → Finset ι} (h : uncut C r l S T) :
    (∑ i ∈ range l, added S i) = (S l).card ∧
    (∑ i ∈ range l, jump C S i) = rk C (S l) ∧
    (∀ i < l, jump C S i + 1 ≤ added S i ∧ added S i ≤ r+1) ∧
    rk C (S l) ≤ l*r ∧ (∑ i ∈ range l, (jump C S i + 1)) ≤ (S l).card := by
  induction l with
  | zero => simp [h.1,rk_empty]
  | succ l ih =>
    obtain ⟨ha,hb,hc,hd,he⟩ := ih ⟨h.1,fun _ hi => h.2 _ (Nat.lt_succ_of_lt hi)⟩
    obtain ⟨_,het,⟨j,hj,hn⟩,hh,_⟩ := h.2 l l.lt_succ_self
    have hs : S l ⊆ S (l+1) := by rw [hh];exact subset_union_left
    have hm := rk_mono C hs
    have hcl := card_le_card hs
    have h1 : jump C S l + 1 ≤ added S l ∧ added S l ≤ r+1 := by
      have h' := dep_growth C het.2 hj hn
      have hu := card_union_le (S l) (T l)
      rw [← hh] at h' hu
      unfold jump added
      have := het.1
      omega
    rw [sum_range_succ,sum_range_succ,sum_range_succ,ha,hb]
    refine ⟨by unfold added;omega,by unfold jump;omega,?_,?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl|rfl
      · exact hc i hl
      exact h1
    · rw [Nat.succ_mul]
      unfold jump added at h1
      omega
    unfold added at h1
    omega

theorem ceil_increment {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    k + k ⌈/⌉ r ≤ (k-1) + ((k-1) ⌈/⌉ r) + 2 ∧
    (r = 1 ∨ k % r = 1 → k + k ⌈/⌉ r = (k-1) + ((k-1) ⌈/⌉ r) + 2) := by
  have he := ceil_succ (a := k-1) hr
  rw [Nat.sub_add_cancel hk] at he
  have hle : (k-1)/r ≤ (k-1) ⌈/⌉ r :=
    Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans ((ceil_le hr).mp le_rfl)) hr
  refine ⟨by omega,fun h => ?_⟩
  have hd : r ∣ k-1 := by
    rcases h with rfl|h
    · exact one_dvd _
    exact ⟨k/r,by have := Nat.div_add_mod k r;omega⟩
  rw [ceil_eq_of_dvd hr hd]
  omega

def claim_42 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K) (d r l : ℕ) (S T : ℕ → Finset ι),
    isCode C d → 0 < r → info C r → uncut C r l S T → rk C (S l) = k-1 →
    (S l).card = ∑ i ∈ range l, added S i ∧ (∑ i ∈ range l, jump C S i) = k-1 ∧
    (∀ i < l, jump C S i + 1 ≤ added S i ∧ added S i ≤ r+1) ∧
    (k-1) ⌈/⌉ r ≤ l ∧ (∑ i ∈ range l, (jump C S i + 1)) ≤ (S l).card ∧
    k-1 + ((k-1) ⌈/⌉ r) ≤ ∑ i ∈ range l, (jump C S i + 1) ∧
    k + k ⌈/⌉ r ≤ (k-1) + ((k-1) ⌈/⌉ r) + 2 ∧
    (r = 1 ∨ k % r = 1 → k + k ⌈/⌉ r = (k-1) + ((k-1) ⌈/⌉ r) + 2)

theorem prove_claim_42 : claim_42 := by
  intro K f fk ι fi di k C d r l S T hc hr _ hs he
  obtain ⟨ha,hb,hc',hd,hh⟩ := uncut_totals C hs
  have hle := (ceil_le hr).mpr (he.ge.trans hd)
  refine ⟨ha.symm,hb.trans he,hc',hle,hh,?_,ceil_increment hc.1 hr⟩
  rw [sum_add_distrib,hb,he,sum_const,card_range,smul_eq_mul,mul_one]
  omega

def cutSteps (r l : ℕ) (S T : ℕ → Finset ι) : Prop :=
  uncut C r l S T ∧ rk C (S l)+2 ≤ k ∧ edge C r (T l) ∧
  (∃ j ∈ T l, j ∉ S l) ∧ rk C (S l ∪ T l) = k ∧
  (∃ U ⊂ T l, S (l+1) = S l ∪ U) ∧ rk C (S (l+1)) = k-1

noncomputable def cutTotal (S : ℕ → Finset ι) (l : ℕ) :=
  (∑ i ∈ range l, (jump C S i + 1)) + jump C S l

omit [Fintype K] [Fintype ι] in
theorem cut_bounds {l : ℕ} {S T : ℕ → Finset ι} (h : cutSteps C r l S T)
    (hr : 0 < r) :
    (S (l+1)).card = (∑ i ∈ range (l+1), added S i) ∧ (k ⌈/⌉ r) ≤ l+1 ∧
    1 ≤ jump C S l ∧ jump C S l ≤ added S l ∧ cutTotal C S l ≤ (S (l+1)).card ∧
    cutTotal C S l = k-1+l ∧ k + k ⌈/⌉ r ≤ cutTotal C S l+2 := by
  obtain ⟨hu,hl,he,_,hf,⟨U,_,hU⟩,hrk⟩ := h
  obtain ⟨ha,hb,_,hd,hh⟩ := uncut_totals C hu
  have hg : S l ⊆ S (l+1) := by rw [hU];exact subset_union_left
  have hm := rk_growth C hg
  have hcl := card_le_card hg
  have hle : k ⌈/⌉ r ≤ l+1 := by
    apply (ceil_le hr).mpr
    rw [Nat.succ_mul,← hf]
    exact (rk_subadd C _ _).trans (Nat.add_le_add hd (edge_rk C he))
  rw [sum_range_succ,ha]
  unfold cutTotal
  rw [sum_add_distrib,hb,sum_const,card_range,smul_eq_mul,mul_one] at hh ⊢
  unfold jump added
  omega

def claim_43 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K) (d r l : ℕ) (S T : ℕ → Finset ι),
    isCode C d → exactDist C d → 0 < r → info C r → cutSteps C r l S T →
    k ⌈/⌉ r ≤ l+1 ∧ (S (l+1)).card = (∑ i ∈ range (l+1), added S i) ∧ cutTotal C S l ≤ (S (l+1)).card ∧
    (∑ i ∈ range l, (jump C S i + 1)) + jump C S l = k + k ⌈/⌉ r - 2

def demoStep : Fin 7 → Fin 4 → ZMod 7 :=
  ![![1,0,0,0], ![1,0,0,0], ![0,1,0,0], ![0,1,0,0],
    ![0,0,1,0], ![0,0,0,1], ![0,0,1,1]]

def stepS (i : ℕ) : Finset (Fin 7) :=
  match i with
  | 0 => ∅
  | 1 => {0,1}
  | 2 => {0,1,2,3}
  | _ => {0,1,2,3,4}

def stepT (i : ℕ) : Finset (Fin 7) :=
  match i with
  | 0 => {0,1}
  | 1 => {2,3}
  | _ => {4,5,6}

def stepUnits : Fin 4 ↪ Fin 7 :=
  ⟨![0,2,4,5],by intro i j;fin_cases i <;> fin_cases j <;> decide⟩

theorem stepSys : systematic demoStep stepUnits := by
  intro i
  ext j
  fin_cases i <;> fin_cases j <;> rfl

theorem step_edges (i : ℕ) : edge demoStep 2 (stepT i) := by
  let a : Fin 7 → ZMod 7 := ![1,-1,1,-1,1,1,-1]
  refine ⟨?_,?_,a,?_,?_⟩
  · match i with
    | 0 => decide
    | 1 => decide
    | l+2 => exact (by decide : ({4,5,6} : Finset (Fin 7)).card ≤ 2+1)
  · match i with
    | 0 => exact ⟨0,by decide⟩
    | 1 => exact ⟨2,by decide⟩
    | l+2 => exact ⟨4,by simp [stepT]⟩
  · intro j _
    exact (by decide : ∀ j : Fin 7, (![1,-1,1,-1,1,1,-1] : Fin 7 → ZMod 7) j ≠ 0) j
  ext j
  rw [Finset.sum_apply _ _ (fun j => a j • demoStep j)]
  match i with
  | 0 => fin_cases j <;> decide
  | 1 => fin_cases j <;> decide
  | l+2 => simp only [stepT];fin_cases j <;> decide

omit [Fintype K] [DecidableEq ι] in
theorem recover_dist_two (hf : rk C univ = k) (he : every C r) : distAtLeast C 2 := by
  rw [distance_iff]
  intro S hs
  obtain ⟨i,_,hn⟩ := find_new C (show rk C S < rk C univ by omega)
  have hi : i ∉ S := fun h => hn (mem_space C h)
  obtain ⟨R,hnr,_,hr⟩ := he i
  have hh : ¬R ⊆ S := fun h => hn (space_mono C h hr)
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hh
  have hne : i ≠ j := by intro h;subst i;contradiction
  have ha := card_le_card (show ({i,j} : Finset ι) ⊆ Sᶜ from by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact mem_compl.mpr hi
    rw [mem_singleton.mp hv]
    exact mem_compl.mpr hj')
  rw [card_pair hne,card_compl] at ha
  omega

theorem step_all : every demoStep 2 := by
  intro i
  have ha : i ∈ stepT 0 ∨ i ∈ stepT 1 ∨ i ∈ stepT 2 := by fin_cases i <;> decide
  rw [recover_edge]
  rcases ha with h|h|h
  · exact ⟨_,step_edges 0,h⟩
  · exact ⟨_,step_edges 1,h⟩
  exact ⟨_,step_edges 2,h⟩

theorem step_full : rk demoStep univ = 4 :=
  le_antisymm (rk_le _ _) ((units_rank demoStep stepSys).symm.trans_le
    (rk_mono _ (subset_univ _)))

theorem step_ranks : rk demoStep (stepS 1) = 1 ∧ rk demoStep (stepS 2) = 2 ∧
    rk demoStep (stepS 3) = 3 := by
  have hlow (U : Finset (Fin 7)) : 4 ≤ rk demoStep U + (units stepUnits \ U).card := by
    have hs : units stepUnits ⊆ U ∪ (units stepUnits \ U) := by
      intro i hi
      by_cases h : i ∈ U
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
    exact (units_rank demoStep stepSys).symm.trans_le
      ((rk_mono _ hs).trans ((rk_subadd _ _ _).trans (Nat.add_le_add_left (rk_card _ _) _)))
  have h1 := hlow (stepS 1)
  have h2 := hlow (stepS 2)
  have h3 := hlow (stepS 3)
  rw [show (units stepUnits \ stepS 1).card = 3 by unfold units;decide] at h1
  rw [show (units stepUnits \ stepS 2).card = 2 by unfold units;decide] at h2
  rw [show (units stepUnits \ stepS 3).card = 1 by unfold units;decide] at h3
  have h4 := dep_rk demoStep (step_edges 0).2
  have h5 := dep_rk demoStep (step_edges 1).2
  rw [show (stepT 0).card = 2 by decide,show stepT 0 = stepS 1 by decide] at h4
  rw [show (stepT 1).card = 2 by decide] at h5
  have h6 := rk_subadd demoStep (stepS 1) (stepT 1)
  rw [show stepS 1 ∪ stepT 1 = stepS 2 by decide] at h6
  have h7 := rk_growth demoStep (show stepS 2 ⊆ stepS 3 by decide)
  rw [show (stepS 2).card = 4 by decide,show (stepS 3).card = 5 by decide] at h7
  omega

theorem step_cut : cutSteps demoStep 2 2 stepS stepT := by
  obtain ⟨h1,h2,h3⟩ := step_ranks
  refine ⟨⟨rfl,?_⟩,by omega,step_edges _,⟨4,by decide,by decide⟩,
    by rw [show stepS 2 ∪ stepT 2 = univ by decide,step_full],⟨{4},by decide,by decide⟩,h3⟩
  intro i hi
  interval_cases i
  · exact ⟨by rw [show stepS 0 = ∅ by rfl,rk_empty];decide,step_edges _,
      ⟨0,by decide,by decide⟩,by decide,h1.trans_lt (by decide)⟩
  exact ⟨by omega,step_edges _,⟨2,by decide,by decide⟩,by decide,h2.trans_lt (by decide)⟩

theorem refute_claim_43 : ¬ claim_43 := by
  intro h
  have hc : isCode demoStep 2 := ⟨by decide,by decide,step_full,
    recover_dist_two demoStep step_full step_all⟩
  have hd : exactDist demoStep 2 := by
    refine ⟨hc.2.2.2,Pi.single 0 1,by simp,?_⟩
    have he : nz (enc demoStep (Pi.single 0 1)) = ({0,1} : Finset (Fin 7)) := by
      ext i
      rw [mem_nz,enc,dotProduct_single,mul_one]
      fin_cases i <;> decide
    rw [he]
    decide
  have hh := h _ _ _ _ _ _ _ _ _ hc hd (by decide) (all_info demoStep step_all step_full) step_cut
  have he := (cut_bounds demoStep step_cut (by decide)).2.2.2.2.2.1
  have hn : cutTotal demoStep stepS 2 = 4 + (4:ℕ) ⌈/⌉ 2 - 2 := hh.2.2.2
  rw [he] at hn
  exact (by decide : 4-1+2 ≠ (4:ℕ) + 4 ⌈/⌉ 2 - 2) hn

omit [Fintype K] [Fintype ι] in
theorem uniform_steps {l : ℕ} {S T : ℕ → Finset ι} (h : uncut C r l S T)
    (he : rk C (S l) = l*r) : ∀ i < l, jump C S i = r ∧ added S i = r+1 := by
  obtain ⟨_,hh,hl,_,_⟩ := uncut_totals C h
  have hle (i) (hi : i ∈ range l) : jump C S i ≤ r := by
    have h1 := hl i (mem_range.mp hi)
    omega
  have ha : (∑ i ∈ range l, jump C S i) = ∑ _ ∈ range l, r := by
    rw [hh,he,sum_const,card_range,smul_eq_mul]
  intro i hi
  have hj := (sum_eq_sum_iff_of_le hle).mp ha i (mem_range.mpr hi)
  have := hl i hi
  exact ⟨hj,by omega⟩

def uncutStructure : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K) (d r l : ℕ) (S T : ℕ → Finset ι),
    isCode C d → info C r → structural k r d (Fintype.card ι) →
    uncut C r l S T → rk C (S l) = k-1 →
      r = 1 ∧ (S l).card+2 = 2*k ∧ l = k-1 ∧ ∀ i < l, added S i = 2 ∧ jump C S i = 1

theorem uncutStructure_proof : uncutStructure := by
  rintro K f fk ι fi di k C d r l S T hc _ ⟨hr,hv,hlt,hN⟩ h he
  obtain ⟨_,hj,_,hl,hh⟩ := uncut_totals C h
  rw [sum_add_distrib,hj,sum_const,card_range,smul_eq_mul,mul_one] at hh
  have hw := (distance_iff C _).mp hc.2.2.2 (S l) (by omega)
  have hmul := Nat.div_mul_cancel hv
  have hle : l+1 ≤ k/r := by omega
  have h1 := Nat.mul_le_mul_right r hle
  rw [Nat.succ_mul,hmul] at h1
  have hr1 : r = 1 := by omega
  subst r
  rw [Nat.div_one] at hN
  rw [mul_one] at hl
  have hs := uniform_steps C h (by rw [mul_one];omega)
  exact ⟨rfl,by omega,by omega,fun i hi => (hs i hi).symm⟩

def cutStructure : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K) (d r l : ℕ) (S T : ℕ → Finset ι),
    isCode C d → info C r → structural k r d (Fintype.card ι) → cutSteps C r l S T →
      1 < r ∧ (S (l+1)).card+2 = k+k/r ∧ l+1 = k/r ∧
      (∀ i < l, jump C S i = r) ∧ jump C S l = r-1

theorem cutStructure_proof : cutStructure := by
  rintro K f fk ι fi di k C d r l S T hc _ ⟨hr,hv,hlt,hN⟩ h
  obtain ⟨_,hle,_,_,hL,hc',_⟩ := cut_bounds C h hr
  rw [ceil_eq_of_dvd hr hv] at hle
  obtain ⟨hu,hl,he,_,hf,_,hrk⟩ := h
  have hw := (distance_iff C _).mp hc.2.2.2 (S (l+1)) (by omega)
  have hmul := Nat.div_mul_cancel hv
  have ht : l+1 = k/r := by omega
  rw [← ht,Nat.succ_mul] at hmul
  have hh := (rk_subadd C (S l) (T l)).trans (Nat.add_le_add_left (edge_rk C he) _)
  have h1 := (uncut_totals C hu).2.2.2.1
  have h2 : rk C (S l) = l*r := by omega
  exact ⟨by omega,by omega,ht,fun i hi => (uniform_steps C hu h2 i hi).1,by unfold jump;omega⟩

def fullExecution (r l : ℕ) (S T : ℕ → Finset ι) : Prop :=
  (uncut C r l S T ∧ rk C (S l) = k-1) ∨ (∃ j, l = j+1 ∧ cutSteps C r j S T)

def claim_44 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K) (d r l : ℕ) (S T : ℕ → Finset ι),
    isCode C d → info C r → structural k r d (Fintype.card ι) → r = 1 → fullExecution C r l S T →
      uncut C r l S T ∧ (S l).card+2 = 2*k ∧ l = k-1 ∧ ∀ i < l, added S i = 2 ∧ jump C S i = 1

theorem prove_claim_44 : claim_44 := by
  rintro K f fk ι fi di k C d r l S T hc hi hp hr (⟨hu,he⟩|⟨j,rfl,h⟩)
  · exact ⟨hu,(uncutStructure_proof K ι k C d r l S T hc hi hp hu he).2⟩
  have hn := (cutStructure_proof K ι k C d r j S T hc hi hp h).1
  omega

def claim_45 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K) (d r l : ℕ) (S T : ℕ → Finset ι),
    isCode C d → info C r → structural k r d (Fintype.card ι) → 1 < r → fullExecution C r l S T →
      ∃ j, l = j+1 ∧ cutSteps C r j S T ∧ (S l).card+2 = k+k/r ∧ l = k/r ∧
        (∀ i < j, jump C S i = r) ∧ jump C S j = r-1

theorem prove_claim_45 : claim_45 := by
  rintro K f fk ι fi di k C d r l S T hc hi hp hr (⟨hu,he⟩|⟨j,rfl,h⟩)
  · have hn := (uncutStructure_proof K ι k C d r l S T hc hi hp hu he).1
    omega
  exact ⟨j,rfl,h,(cutStructure_proof K ι k C d r j S T hc hi hp h).2⟩

variable {X : Type} [AddCommGroup X] [Module K X] [Fintype X]

omit [Fintype K] in
theorem linear_preimage_count (f : U →ₗ[K] X) (hf : Function.Surjective f) (P : X → Prop) :
    (univ.filter fun u => P (f u)).card =
      (univ.filter P).card * Fintype.card (LinearMap.ker f) := by
  choose g hg using hf
  let e : {u // P (f u)} ≃ {v // P v} × LinearMap.ker f :=
    { toFun := fun u => (⟨f u.val,u.property⟩,⟨u.val - g (f u.val),by
        rw [LinearMap.mem_ker,map_sub,hg,sub_self]⟩)
      invFun := fun z => ⟨z.2.val + g z.1.val,by
        rw [map_add,show f z.2.val = 0 from z.2.property,hg,zero_add];exact z.1.property⟩
      left_inv := by
        intro u
        apply Subtype.ext
        exact sub_add_cancel _ _
      right_inv := by
        rintro ⟨v,u⟩
        have he : f (u.val + g v.val) = v.val := by
          rw [map_add,show f u.val = 0 from u.property,hg,zero_add]
        apply Prod.ext
        · exact Subtype.ext he
        exact Subtype.ext (show u.val + g v.val - g (f (u.val + g v.val)) = u.val by
          rw [he,add_sub_cancel_right]) }
  have he := Fintype.card_congr e
  rwa [Fintype.card_prod,Fintype.card_subtype,Fintype.card_subtype] at he

omit [Fintype K] in
theorem linear_uniform (f : U →ₗ[K] X) (hf : Function.Surjective f) (P : X → Prop) :
    ((univ.filter fun u => P (f u)).card : ℝ) / Fintype.card U =
      ((univ.filter P).card : ℝ) / Fintype.card X := by
  have ht := linear_preimage_count f hf (fun _ => True)
  simp only [filter_true,card_univ] at ht
  rw [linear_preimage_count f hf P,ht,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ (by positivity)

def projectRow (L : Submodule K (ι → K)) (S : Finset ι) : L →ₗ[K] (S → K) where
  toFun x := fun j => x.val j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype K] in
theorem core_surj (L : Submodule K (ι → K)) (S : Finset ι) (hc : core L S) :
    Function.Surjective (projectRow (orth L) S) := by
  let pr := projectRow (orth L) S
  intro y
  by_contra hn
  have hnot : y ∉ LinearMap.range pr := hn
  obtain ⟨f,hne,hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  obtain ⟨a,rfl⟩ := (dotProductEquiv K S).surjective f
  let u : ι → K := fun i => if hi : i ∈ S then a ⟨i,hi⟩ else 0
  have hu : nz u ⊆ S := by
    intro i hi
    by_contra h
    exact mem_nz.mp hi (by simp [u,h])
  have hm : u ∈ L := by
    rw [orth_orth]
    intro z hz
    have he := hker (LinearMap.mem_range_self pr (⟨z,hz⟩ : orth L))
    change a ⬝ᵥ (fun i => z i.val) = 0 at he
    rw [dotProduct,← sum_subset (subset_univ S) (fun i _ hi => by simp [u,hi]),
      ← sum_coe_sort S (fun i => u i * z i)]
    simpa [dotProduct,u] using he
  have hh := hc u hm hu
  have ha : a = 0 := by
    ext i
    simpa [u] using congrFun hh i.val
  exact hne (by rw [ha,map_zero];rfl)

noncomputable def sampleRestrict (L : Submodule K (ι → K)) (S : Finset ι) (k : ℕ) :
    (Fin k → orth L) →ₗ[K] (Fin k → S → K) where
  toFun x := fun i => projectRow (orth L) S (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sampleCols (L : Submodule K (ι → K)) (x : Fin k → orth L) (j : ι) (i : Fin k) : K :=
  (x i).val j

omit [Fintype K] [DecidableEq ι] in
theorem sample_rank (L : Submodule K (ι → K)) (S : Finset ι) (x : Fin k → orth L) :
    LinearIndependent K (sampleRestrict L S k x) ↔ rk (sampleCols L x) S = k := by
  let M : Matrix (Fin k) S K := Matrix.of fun i j => (x i).val j.val
  have he : rk (sampleCols L x) S = M.rank := by
    rw [rk,space,Set.image_eq_range,Matrix.rank_eq_finrank_span_cols]
    rfl
  rw [he]
  change LinearIndependent K M.row ↔ _
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,Matrix.rank_eq_finrank_span_row,
    Fintype.card_fin]
  exact eq_comm

noncomputable def chance {A : Type} [Fintype A] (P : A → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / Fintype.card A

noncomputable def nonsing (q k : ℕ) : ℝ :=
  ∏ i ∈ range k, (1 - 1 / (q:ℝ)^(i+1))

theorem independent_chance (h : finrank K U = k) :
    chance (fun s : Fin k → U => LinearIndependent K s) = nonsing (Fintype.card K) k := by
  have he := card_linearIndependent (K := K) (V := U) (k := k) h.ge
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,h] at he
  have hc : Fintype.card U = Fintype.card K ^ k := by
    rw [Module.card_eq_pow_finrank (K := K),h]
  let q := Fintype.card K
  have hq : 0 < q := Fintype.card_pos
  have hq' : (0:ℝ) < q := by positivity
  rw [chance,he,Fintype.card_fun,hc,Fintype.card_fin,
    Fin.prod_univ_eq_prod_range (fun i => Fintype.card K ^ k - Fintype.card K ^ i),Nat.cast_prod]
  change (∏ i ∈ range k, ((q^k - q^i:ℕ):ℝ)) / (((q^k)^k:ℕ):ℝ) = nonsing q k
  rw [Nat.cast_pow,Nat.cast_pow,show ((q:ℝ)^k)^k = ∏ _ ∈ range k, (q:ℝ)^k by rw [prod_const,card_range],← prod_div_distrib]
  rw [nonsing,← prod_range_reflect (fun i => 1 - 1 / (q:ℝ)^(i+1)) k]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [Nat.cast_sub (Nat.pow_le_pow_right hq hi'.le),Nat.cast_pow,Nat.cast_pow,
    sub_div,div_self (by positivity),show k-1-i+1=k-i by omega]
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul,← pow_add,Nat.add_sub_of_le hi'.le]

theorem rank_chance (L : Submodule K (ι → K)) {S : Finset ι} (hs : S.card = k) (hc : core L S) :
    chance (fun x : Fin k → orth L => rk (sampleCols L x) S = k) = nonsing (Fintype.card K) k := by
  have hf : Function.Surjective (sampleRestrict L S k) := by
    intro y
    choose g hg using fun i => core_surj L S hc (y i)
    exact ⟨g,funext hg⟩
  have h := linear_uniform _ hf (fun s => LinearIndependent K s)
  rw [show (fun x : Fin k → orth L => rk (sampleCols L x) S = k) =
    (fun x => LinearIndependent K (sampleRestrict L S k x)) by funext x;exact propext (sample_rank _ _ _).symm]
  exact h.trans (independent_chance (K := K) (U := S → K)
    (by rw [finrank_pi,Fintype.card_coe,hs]))

theorem nonsing_bounds (q k : ℕ) (hq : 1 ≤ q) :
    (1-1/(q:ℝ))^k ≤ nonsing q k ∧ nonsing q k ≤ 1 := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0:ℝ) < q := by linarith
  have hu : 0 ≤ (1-1/(q:ℝ)) := sub_nonneg.mpr ((div_le_one h0).mpr hq')
  induction k with
  | zero => simp [nonsing]
  | succ k ih =>
    have h1 : 1-1/(q:ℝ) ≤ 1-1/(q:ℝ)^(k+1) :=
      sub_le_sub_left (one_div_le_one_div_of_le h0 (by
        exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero k) q)) _
    have h2 : 1-1/(q:ℝ)^(k+1) ≤ 1 := sub_le_self _ (by positivity)
    have h3 := (pow_nonneg hu k).trans ih.1
    rw [nonsing,prod_range_succ,pow_succ]
    exact ⟨mul_le_mul ih.1 h1 hu h3,(mul_le_mul_of_nonneg_left h2 h3).trans
      (by rw [mul_one];exact ih.2)⟩

theorem chance_and_bound {A B : Type} [Fintype A] [Nonempty A] (D : Finset B)
    (P : B → A → Prop) (p : ℝ) (h : ∀ i ∈ D, chance (P i) = p) :
    1 - D.card*(1-p) ≤ chance (fun x => ∀ i ∈ D, P i x) := by
  let bad (i) := univ.filter (fun x => ¬P i x)
  let Q := fun x => ∀ i ∈ D, P i x
  let good := univ.filter Q
  have he : goodᶜ = D.biUnion bad := by
    ext x
    simp [bad,good,Q]
  have ht : (0:ℝ) < Fintype.card A := by positivity
  have hb (i) (hi : i ∈ D) : ((bad i).card : ℝ) = (1-p)*Fintype.card A := by
    have h1 := h i hi
    rw [chance,div_eq_iff ht.ne'] at h1
    have h2 := card_filter_add_card_filter_not (s := univ) (P i)
    rw [card_univ] at h2
    have he' : (univ.filter fun x => ¬P i x).card = (bad i).card := rfl
    rw [he'] at h2
    have h3 := congrArg (fun n : ℕ => (n:ℝ)) h2
    rw [Nat.cast_add] at h3
    linarith
  have hh : goodᶜ.card + good.card = Fintype.card A := by
    rw [card_compl,Nat.sub_add_cancel (card_le_univ _)]
  have hle : (goodᶜ.card : ℝ) ≤ ∑ i ∈ D, ((bad i).card : ℝ) := by
    rw [he]
    exact_mod_cast (card_biUnion_le (s := D) (t := bad))
  rw [sum_congr rfl hb,sum_const,nsmul_eq_mul] at hle
  have he' : (goodᶜ.card:ℝ) + good.card = Fintype.card A := by exact_mod_cast hh
  rw [chance,le_div_iff₀ ht]
  suffices ht' :  (1 - (D.card:ℝ)*(1-p))*Fintype.card A ≤ good.card by
    apply le_trans ht'
    apply Nat.cast_le.mpr
    apply card_le_card
    intro a ha
    exact (@Finset.mem_filter A Q (fun a => Classical.propDecidable _) univ a).mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  linarith

theorem gp_chance (L : Submodule K (ι → K)) (k : ℕ) :
    1 - ((Fintype.card ι).choose k:ℝ)*(1-nonsing (Fintype.card K) k) ≤
      chance (fun x : Fin k → orth L => general (sampleCols L x) L) := by
  let D := (univ.powersetCard k).filter (core L)
  have hD : D.card ≤ (Fintype.card ι).choose k :=
    (card_filter_le _ _).trans_eq (by rw [card_powersetCard,card_univ])
  let P := fun S (x : Fin k → orth L) => rk (sampleCols L x) S = k
  have he : (fun x : Fin k → orth L => general (sampleCols L x) L) =
      (fun x => ∀ S ∈ D, P S x) := by
    funext x
    apply propext
    constructor
    · intro h S hs
      exact h.2 S (mem_powersetCard.mp (mem_filter.mp hs).1).2 (mem_filter.mp hs).2
    intro h
    refine ⟨?_,fun S hs hc => h S (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hs⟩,hc⟩)⟩
    intro a ha
    funext j
    rw [Finset.sum_apply _ _ (fun i => a i • sampleCols L x i)]
    exact (x j).property a ha
  rw [he]
  have hle := (nonsing_bounds (Fintype.card K) k Fintype.card_pos).2
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hD)
    (sub_nonneg.mpr hle)) _) (chance_and_bound D P _ ?_)
  intro S hs
  exact rank_chance L (mem_powersetCard.mp (mem_filter.mp hs).1).2 (mem_filter.mp hs).2

theorem chance_arithmetic (n k q : ℕ) (hq : k*n^k < q) :
    1 - (n.choose k : ℝ)*(1-nonsing q k) ≥
      1 - (n.choose k : ℝ)*(1-(1-1/(q:ℝ))^k) ∧
    1 - (n.choose k : ℝ)*(1-(1-1/(q:ℝ))^k) ≥ 1-(n:ℝ)^k*((k:ℝ)/q) ∧
    1-(n:ℝ)^k*((k:ℝ)/q) > 0 := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hl : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hb := (nonsing_bounds q k (by omega)).1
  have h1 : 1/(q:ℝ) ≤ 1 := (div_le_one hp).mpr hl
  have h2 : 1-(1-1/(q:ℝ))^k ≤ (k:ℝ)/q := by
    have h := one_add_mul_le_pow (a := -(1/(q:ℝ))) (by linarith) k
    rw [← sub_eq_add_neg,mul_neg,← mul_div_assoc,mul_one] at h
    linarith
  have h3 : (n.choose k:ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.choose_le_pow n k
  refine ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) (by positivity)) _,
    sub_le_sub_left ((mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ n.choose k)).trans
      (mul_le_mul_of_nonneg_right h3 (by positivity))) _,?_⟩
  apply sub_pos.mpr
  rw [← mul_div_assoc,div_lt_one hp,mul_comm]
  exact_mod_cast hq

def generalPrinted (L : Submodule K (ι → K)) : Prop :=
  (∀ a ∈ L, (∑ i, a i • C i) = 0) ∧ ∀ S : Finset ι, S.card = k → printCore L S → rk C S = k

omit [Fintype K] [DecidableEq ι] in
theorem printed_implies_core {L : Submodule K (ι → K)} {S : Finset ι}
    (h : printCore L S) : core L S :=
  fun a ha hs => (h a ha hs).elim

theorem general_to_printed (L : Submodule K (ι → K)) (k : ℕ) :
    chance (fun x : Fin k → orth L => general (sampleCols L x) L) ≤
      chance (fun x : Fin k → orth L => generalPrinted (sampleCols L x) L) := by
  unfold chance
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro x hx
  have h := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,h.1,fun S hs hc => h.2 S hs (printed_implies_core hc)⟩

def claim_46 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Submodule K (ι → K)) (k : ℕ), 0 < k →
    let n := Fintype.card ι
    let q := Fintype.card K
    k*n^k < q →
    chance (fun x : Fin k → orth L => generalPrinted (sampleCols L x) L) ≥
      1 - (n.choose k : ℝ)*(1-nonsing q k) ∧
    1 - (n.choose k : ℝ)*(1-nonsing q k) ≥
      1 - (n.choose k : ℝ)*(1-(1-1/(q:ℝ))^k) ∧
    1 - (n.choose k : ℝ)*(1-(1-1/(q:ℝ))^k) ≥ 1-(n:ℝ)^k*((k:ℝ)/q) ∧
    1-(n:ℝ)^k*((k:ℝ)/q) > 0

theorem prove_claim_46 : claim_46 := by
  intro K f fk ι fi di L k _ n q hq
  exact ⟨(gp_chance L k).trans (general_to_printed L k),chance_arithmetic _ _ _ hq⟩

def uniform_restriction : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Submodule K (ι → K)) (k : ℕ), 0 < k → k*(Fintype.card ι)^k < Fintype.card K →
    (∀ (x : Fin k → orth L) a, a ∈ L → (∑ i, a i • sampleCols L x i) = 0) ∧
    ∀ S : Finset ι, S.card = k → core L S →
      ∀ v : Fin k → S → K, chance (fun x => sampleRestrict L S k x = v) =
        1 / (Fintype.card (Fin k → S → K):ℝ)

theorem prove_uniform_restriction : uniform_restriction := by
  intro K f fk ι fi di L k _ _
  constructor
  · intro x a ha
    funext j
    rw [Finset.sum_apply _ _ (fun i => a i • sampleCols L x i)]
    exact (x j).property a ha
  intro S _ hc v
  have hf : Function.Surjective (sampleRestrict L S k) := by
    intro y
    choose g hg using fun i => core_surj L S hc (y i)
    exact ⟨g,funext hg⟩
  have he : chance (fun x => sampleRestrict L S k x = v) = chance (fun z => z = v) :=
    linear_uniform _ hf (fun z => z = v)
  have hu (A : Type) [Fintype A] (v : A) :
      chance (fun z => z = v) = 1 / (Fintype.card A : ℝ) := by
    unfold chance
    congr 1
    norm_cast
    apply card_eq_one.mpr
    refine ⟨v,?_⟩
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
  exact he.trans (hu _ _)

def claim_47 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Submodule K (ι → K)) (k : ℕ), 0 < k → k*(Fintype.card ι)^k < Fintype.card K →
    (∀ (x : Fin k → orth L) a, a ∈ L → (∑ i, a i • sampleCols L x i) = 0) ∧
    ∀ S : Finset ι, S.card = k → printCore L S →
      ∀ v : Fin k → S → K, chance (fun x => sampleRestrict L S k x = v) =
        1 / (Fintype.card (Fin k → S → K):ℝ)

theorem prove_claim_47 : claim_47 := by
  intro K f fk ι fi di L k hk hq
  have h := prove_uniform_restriction K ι L k hk hq
  exact ⟨h.1,fun S hs hc => h.2 S hs (printed_implies_core hc)⟩

omit [Fintype K] in
theorem info_redundant (hi : info C r) : every C k := by
  intro i
  have hsub : shortSet C r ⊆ univ := subset_univ _
  have ht : space C (shortSet C r) ≤ space C (univ.erase i) := by
    apply (space_le C).mpr
    intro j hj
    by_cases h : j = i
    · subst j
      obtain ⟨R,hn,_,hv⟩ := (mem_short C).mp hj
      exact space_mono C (show R ⊆ univ.erase i from fun a ha =>
        mem_erase.mpr ⟨fun he => hn (he ▸ ha),mem_univ _⟩) hv
    exact mem_space C (mem_erase.mpr ⟨h,mem_univ _⟩)
  have hh : space C (univ.erase i) = ⊤ :=
    top_unique (((rk_full C _).mp hi).symm.le.trans ht)
  obtain ⟨B,hb,hcard,he⟩ := columns_basis C (univ.erase i)
  exact ⟨B,fun h => notMem_erase _ _ (hb h),hcard.trans_le (rk_le _ _),
    by rw [he,hh];exact Submodule.mem_top⟩

def claim_48 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r, isCode C d → 0 < r → info C r →
      k ≤ (Fintype.card ι - k)*r ∧ d-1 ≤ Fintype.card ι - k

theorem prove_claim_48 : claim_48 := by
  intro K f fk ι fi di k C d r hc hr hi
  have ht := recover_dist_two C hc.2.2.1 (info_redundant C hi)
  have h2 : isCode C 2 := ⟨hc.1,by decide,hc.2.2.1,ht⟩
  have hu := lower_r C h2 hr hi
  have h1 := lower_r C hc hr hi
  have h3 : 0 < k ⌈/⌉ r := (ceil_lt hr).mpr (by rw [zero_mul];exact hc.1)
  exact ⟨(ceil_le hr).mp (by omega),by omega⟩

def claim_49 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d, isCode C d →
      ∀ E : Finset ι, E.card < d → ∀ x y, (∀ i ∉ E, enc C x i = enc C y i) → x = y

theorem prove_claim_49 : claim_49 := by
  intro K f fk ι fi di k C d hc E he x y h
  by_contra hn
  have hs : nz (enc C (x-y)) ⊆ E := by
    intro i hi
    by_contra he
    apply mem_nz.mp hi
    rw [enc,dotProduct_sub]
    exact sub_eq_zero.mpr (h _ he)
  exact he.not_ge ((hc.2.2.2 _ (sub_ne_zero.mpr hn)).trans (card_le_card hs))

def simplexB : Fin 7 → Fin 3 → ZMod 2 :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0], ![0,1,1], ![1,0,1], ![1,1,1]]

def simplexUnit : Fin 3 ↪ Fin 7 := Fin.castLEEmb (by decide)

theorem simplex_local : systematicInfo simplexB simplexUnit 2 := by
  have he : systematic simplexB simplexUnit := by
    intro i
    ext j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨he,?_⟩
  have hh (j : Fin 7) (hj : j = 3 ∨ j = 4) (i : Fin 3) (hm : simplexB j i ≠ 0) :
      recover simplexB (simplexUnit i) 2 := by
    apply basis_via _ he _ hm
    · rcases hj with rfl|rfl
      · have : nz (simplexB 3) = {0,1} := by
          ext u
          rw [mem_nz]
          fin_cases u <;> decide
        rw [this];decide
      have : nz (simplexB 4) = {1,2} := by
        ext u
        rw [mem_nz]
        fin_cases u <;> decide
      rw [this];decide
    rcases hj with rfl|rfl <;> unfold units <;> decide
  intro i
  fin_cases i
  · exact hh 3 (.inl rfl) _ (by decide)
  · exact hh 3 (.inl rfl) _ (by decide)
  exact hh 4 (.inr rfl) _ (by decide)

theorem simplex_code : isCode simplexB 4 := by
  have hw : ∀ x : Fin 3 → ZMod 2, x ≠ 0 →
      4 ≤ ∑ j : Fin 7, if enc simplexB x j = 0 then (0:ℕ) else 1 := by
    decide
  have hd : distAtLeast simplexB 4 := by
    intro x hx
    rw [weight_as_sum]
    refine (hw x hx).trans ?_
    apply sum_le_sum
    intro i _
    by_cases h : enc simplexB x i = 0
    · simp [h,b_zero]
    simp [h,b_ne]
  exact ⟨by decide,by decide,full_of_dist _ (by decide) hd,hd⟩

omit [Fintype K] in
theorem no_binary_optimal (D : ι → Fin 4 → ZMod 2) (hn : Fintype.card ι = 8)
    (hc : isCode D 4) (hi : info D 2) : False := by
  obtain ⟨F,B,he,hs⟩ := prove_claim_34 _ _ _ _ _ hi
  have hf : Function.Injective (enc F) := by
    apply (prove_claim_33 _ _ _ F).mpr
    exact le_antisymm (rk_le _ _) ((units_rank F hs.1).symm.trans_le (rk_mono F (subset_univ _)))
  have hcd : isCode F 4 := by
    refine ⟨by decide,by decide,(prove_claim_33 _ _ _ _).mp hf,?_⟩
    intro x hx
    obtain ⟨y,hy⟩ : enc F x ∈ Set.range (enc D) := by rw [← he];exact ⟨x,rfl⟩
    have hy0 : y ≠ 0 := by
      intro h
      subst y
      apply hx
      apply hf
      rw [← hy]
      ext i
      rw [enc,enc,dotProduct_zero,dotProduct_zero]
    rw [← hy]
    exact hc.2.2.2 y hy0
  have hp : smallParams 4 2 4 (Fintype.card ι) := by rw [hn];unfold smallParams structural;decide
  have hh := (count_edges F hcd (sys_info F hs) hp).2.2.2
  obtain ⟨a,b,hab,hu⟩ := card_eq_two.mp (show (shortSet F 2)ᶜ.card = 2 from hh)
  have ha : a ∉ shortSet F 2 := mem_compl.mp (by rw [hu];simp)
  have hb : b ∉ shortSet F 2 := mem_compl.mp (by rw [hu];simp)
  have eq : F a = F b := by
    ext i
    exact (by decide : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x = y) _ _ (dense F hs hcd hp ha i)
      (dense F hs hcd hp hb i)
  exact ha ((mem_short F).mpr ⟨{b},by simp [hab],by simp,eq.symm ▸ mem_space F (mem_singleton_self b)⟩)

theorem simplex_cannot_grow {m : ℕ} (hm : 3 < m) (D : ι → Fin m → ZMod 2)
    (hn : Fintype.card ι + 3 = 7 + m) (hc : isCode D 4) (hi : info D 2) : False := by
  have hl := lower_r D hc (by decide : 0 < 2) hi
  have hb : m ≤ 2*2 := (ceil_le (by decide : 0 < 2)).mp (by omega)
  have he : m = 4 := by omega
  subst m
  exact no_binary_optimal D (by omega) hc hi

theorem ceiling_stable {r k : ℕ} (hr : 0 < r) (hn : ¬ r ∣ k) :
    (k+1) ⌈/⌉ r = k ⌈/⌉ r := by
  have h : k ≤ (k ⌈/⌉ r)*r := (ceil_le hr).mp le_rfl
  have e : k ≠ (k ⌈/⌉ r)*r := fun he => hn ⟨_,he.trans (Nat.mul_comm _ _)⟩
  exact le_antisymm ((ceil_le hr).mpr (by omega))
    ((ceil_le hr).mpr (Nat.le_of_succ_le ((ceil_le hr).mp le_rfl)))

def zeroPad (s : ℕ) : ι ⊕ Fin s → Fin k → K := Sum.elim C (fun _ => 0)

omit [Fintype K] [DecidableEq ι] in
theorem zeroPad_weight (s : ℕ) (x : Fin k → K) :
    (nz (enc (zeroPad C s) x)).card = (nz (enc C x)).card := by
  rw [weight_as_sum,weight_as_sum,Fintype.sum_sum_type]
  simp [enc,zeroPad,b_zero]

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem zeroPad_local (s : ℕ) {B : Fin k ↪ ι} (hi : systematicInfo C B r) :
    systematicInfo (zeroPad C s) (B.trans Function.Embedding.inl) r := by
  refine ⟨fun i => hi.1 i,?_⟩
  intro j
  obtain ⟨R,hn,hr,h⟩ := hi.2 j
  refine ⟨R.map Function.Embedding.inl,?_,by rwa [card_map],?_⟩
  · simpa using hn
  have le : space C R ≤ space (zeroPad C s) (R.map Function.Embedding.inl) := by
    apply (space_le C).mpr
    intro i hi
    exact mem_space (zeroPad C s) (mem_map.mpr ⟨i,hi,rfl⟩)
  exact le h

def largerAlphabet : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r, isCode C d → exactDist C d →
      0 < r → info C r → ¬ r ∣ k →
      ∃ (m : ℕ) (L : Type) (_ : Field L) (_ : Fintype L)
        (J : Type) (_ : Fintype J) (_ : DecidableEq J) (D : J → Fin m → L),
        k < m ∧ Fintype.card J + k = Fintype.card ι + m ∧ isCode D d ∧ exactDist D d ∧ info D r

theorem largerAlphabet_proof : largerAlphabet := by
  intro K f fk ι fi di k C d r hc he hr hi hv
  have hd : 2 ≤ d := by
    obtain ⟨x,hx,hw⟩ := he.2
    rw [← hw]
    exact recover_dist_two C hc.2.2.1 (info_redundant C hi) _ hx
  obtain ⟨N,hN⟩ := prove_claim_38 (k+1) r d (Nat.succ_pos _) hr hd
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (N+1)
  let _ : Fact p.Prime := ⟨hq⟩
  obtain ⟨a,H,β,_,_,hc',he',hi',hl⟩ := hN (ZMod p) (by rwa [ZMod.card])
  let F := sysGen (splitCheck a H β)
  let M := Fin (k+1) ⊕ (Fin ((k+1) ⌈/⌉ r) ⊕ Fin (d-2))
  let s := Fintype.card ι + 1 - Fintype.card M
  have hm : Fintype.card M ≤ Fintype.card ι + 1 := by
    have hu := lower_r C hc hr hi
    change optimalLen (Fintype.card M) (k+1) r d at hl
    unfold optimalLen at hl
    have hs := ceiling_stable hr hv
    omega
  have hdist : distAtLeast (zeroPad F s) d := by
    intro x hx
    rw [zeroPad_weight]
    exact he'.1 _ hx
  refine ⟨k+1,ZMod p,inferInstance,inferInstance,M ⊕ Fin s,inferInstance,inferInstance,
    zeroPad F s,by omega,?_,⟨by omega,hc.2.1,full_of_dist _ hc.2.1 hdist,hdist⟩,
      ⟨hdist,?_⟩,sys_info _ (zeroPad_local F s hi')⟩
  · rw [Fintype.card_sum,Fintype.card_fin]
    unfold s
    omega
  obtain ⟨x,hx,hw⟩ := he'.2
  exact ⟨x,hx,(zeroPad_weight F s x).trans hw⟩

def claim_50 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r, isCode C d → exactDist C d → 0 < r → info C r → ¬ r ∣ k →
      ∃ (m : ℕ) (J : Type) (_ : Fintype J) (_ : DecidableEq J) (D : J → Fin m → K),
        k < m ∧ Fintype.card J + k = Fintype.card ι + m ∧ isCode D d ∧ exactDist D d ∧ info D r

theorem refute_claim_50 : ¬ claim_50 := by
  intro h
  have hI := sys_info simplexB simplex_local
  have hD := tight_dist simplexB simplex_code hI (by decide) (by unfold optimalLen;decide)
  obtain ⟨m,J,fi,di,D,hm,hn,hc,_,hi⟩ :=
    h _ _ _ simplexB 4 2 simplex_code hD (by decide) hI (by decide)
  rw [Fintype.card_fin] at hn
  exact simplex_cannot_grow hm D hn hc hi

def claim_51 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r, isCode C d → info C r →
      structural k r d (Fintype.card ι) → r < d+3 →
      ∃ I L H : Finset ι, partition3 I L H ∧ I.card = k ∧ L.card = k/r ∧ H.card = d-2 ∧
        (∀ i ∈ I ∪ L, atCost C i r) ∧ (∀ i ∈ H, ¬ recover C i r)

theorem refute_claim_51 : ¬ claim_51 := by
  intro h
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (4*9^4+1)
  let _ : Fact p.Prime := ⟨hq⟩
  obtain ⟨hn,F,hc,_,he⟩ := prove_claim_15 (ZMod p) 9 4 2 5 (by decide)
    (by decide) (by decide) (by decide) (by rwa [ZMod.card]) (by decide)
    (by unfold optimalLen;decide)
  obtain ⟨_,_,H,_,_,_,hh,_,hb⟩ := h (ZMod p) _ _ F 5 2 hc
    (all_info _ he hc.2.2.1) (by rw [hn];unfold structural;decide) (by decide)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < H.card by rw [hh];decide)
  exact hb i hi (he i)

theorem printed_gp (L : Submodule K (ι → K)) (k : ℕ) (hk : 0 < k)
    (hq : k*(Fintype.card ι)^k < Fintype.card K) :
    ∃ F : ι → Fin k → K, (∀ a ∈ L, (∑ i, a i • F i) = 0) ∧
      ∀ S : Finset ι, S.card = k → printCore L S → rk F S = k := by
  obtain ⟨F,hF,h⟩ := prove_claim_13 K ι L k hk hq
  exact ⟨F,hF,fun S hs hc => h S hs (fun a ha hu => (hc a ha hu).elim)⟩

def claim_52 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n k r d : ℕ), 0 < n → 0 < k → 0 < r → 2 ≤ d →
    k*n^k < Fintype.card K → r+1 ∣ n → optimalLen n k r d →
    let t := n/(r+1)
    k+t ≤ n ∧ ∃ S : Finset (Grid t r), S.card = k ∧ core (repSpace K t r) S

theorem prove_claim_52 : claim_52 := by
  intro K f fk n k r d hn hk hr hd hq hv he t
  have hm : t*r+t = n := by rw [← Nat.mul_succ];exact Nat.div_mul_cancel hv
  have hb : k ≤ t*r := by
    by_contra! h
    have := (ceil_lt hr).mpr h
    unfold optimalLen at he
    omega
  refine ⟨by omega,?_⟩
  obtain ⟨U,_,hu,h⟩ := prune (slab r) (slab_packets t r) univ
  have hj := card_le_univ (whole (slab (t := t) r) univ)
  rw [Fintype.card_fin] at hj
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_succ] at hu
  obtain ⟨S,hs,hh⟩ := exists_subset_card_eq (show k ≤ U.card by omega)
  exact ⟨S,hh,smaller_core hs ((rep_core _).mpr h)⟩

def claim_53 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (t r : ℕ),
    repSpace K t r = Submodule.span K (Set.range (packCheck (K := K) (t := t) r)) ∧
    (∀ v ∈ repSpace K t r, ∃ T : Finset (Fin t), nz v = T.biUnion (slab r)) ∧
    (∀ (k : ℕ) (S : Finset (Grid t r)), S.card = k → (core (repSpace K t r) S ↔ ∀ i, ¬ slab r i ⊆ S))

theorem prove_claim_53 : claim_53 := by
  intro K f fk t r
  refine ⟨le_antisymm ?_ (Submodule.span_le.mpr ?_),?_,fun _ S _ => rep_core S⟩
  · intro v hv
    have he : v = ∑ i : Fin t, v (i,0) • packCheck r i := by
      ext ⟨j,a⟩
      simp [Finset.sum_apply,packCheck,hv j a 0]
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · rintro _ ⟨i,rfl⟩
    exact packCheck_mem r i
  intro v hv
  refine ⟨univ.filter (fun i => v (i,0) ≠ 0),?_⟩
  ext ⟨i,j⟩
  simp [mem_nz,in_slab,hv i j 0]

def claim_54 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ (B : Fin k ↪ ι) d r, isCode C d → 2 ≤ d →
    structural k r d (Fintype.card ι) → canonical C B r d → exactDist C d ∧
    ∃ E : Finset ι, E.card = d ∧ ∃ x y, x ≠ y ∧ ∀ i ∉ E, enc C x i = enc C y i

theorem prove_claim_54 : claim_54 := by
  intro K f fk ι fi di k C B d r hc _ hp h
  have he : exactDist C d := tight_dist C hc (prove_claim_35 K ι k C B r d h).2 hp.1
    (by rw [optimalLen,ceil_eq_of_dvd hp.1 hp.2.1];exact hp.2.2.2)
  obtain ⟨v,hv,hw⟩ := he.2
  refine ⟨he,nz (enc C v),hw,v,0,hv,?_⟩
  intro i hi
  change enc C v i = C i ⬝ᵥ 0
  rw [dotProduct_zero]
  exact not_ne_iff.mp (mt mem_nz.mpr hi)

def folded (W : Fin t ⊕ Fin g → Fin k → K) (a : Fin t → K) : Fin k → K :=
  ∑ l, a l • W (.inl l)

def tailCols (W : Fin t ⊕ Fin g → Fin k → K) (l : Fin g) := W (.inr l)

omit [Fintype K] in
theorem tail_correct (W : Fin t ⊕ Fin g → Fin k → K) (hw : pyramid W)
    (hH : ∀ l, nz (W (.inr l)) = univ) (I : Finset (Fin k)) (J : Finset (Fin g))
    (hc : I.card ≤ J.card) : corrects (tailCols W) I J := by
  let B : Fin g ↪ Fin t ⊕ Fin g := Function.Embedding.inr
  have h : hall W I (J.map B) := by
    intro S hs
    by_cases hn : S.Nonempty
    · obtain ⟨i,hi⟩ := hn
      apply ((card_le_card hs).trans hc).trans
      rw [← card_map (f := B) (s := J)]
      apply card_le_card
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
      exact (nbr_mem W).mpr ⟨hz,i,hi,mem_nz.mp (by change i ∈ nz (W (.inr j));rw [hH];exact mem_univ _)⟩
    simp [not_nonempty_iff_eq_empty.mp hn]
  rw [correct_zero]
  intro x hx he
  apply (correct_zero W _ _).mp (hw _ _ h) x hx
  intro j hj
  obtain ⟨l,hl,rfl⟩ := mem_map.mp hj
  exact he l hl

omit [Fintype K] in
theorem fold_detect (W : Fin t ⊕ Fin g → Fin k → K) (hw : pyramid W)
    (hH : ∀ l, nz (W (.inr l)) = univ) (hL : ∀ i, ∃ l, W (.inl l) i ≠ 0)
    (I : Finset (Fin k)) (J : Finset (Fin g)) (hc : I.card = J.card+1)
    (x : Fin k → K) (hx : nz x ⊆ I) (he : ∀ j ∈ J, enc (tailCols W) x j = 0) (hn : x ≠ 0) :
    (fun l => W (.inl l) ⬝ᵥ x) ≠ 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨l,hl⟩ := hL i
  let B : Fin g ↪ Fin t ⊕ Fin g := Function.Embedding.inr
  let A := insert (Sum.inl l) (J.map B)
  have h : hall W I A := by
    intro S hs
    by_cases hn : S.Nonempty
    · obtain ⟨u,hu⟩ := hn
      have hh : J.map B ⊆ nbr W A S := by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
        refine (nbr_mem W).mpr ⟨mem_insert_of_mem hz,u,hu,mem_nz.mp ?_⟩
        change u ∈ nz (W (.inr j))
        rw [hH];exact mem_univ _
      by_cases hiS : i ∈ S
      · have hsub := insert_subset ((nbr_mem W).mpr
          ⟨show Sum.inl l ∈ A from mem_insert_self _ _,i,hiS,hl⟩) hh
        have hle := card_le_card hsub
        rw [card_insert_of_notMem (by simp [B]),card_map,← hc] at hle
        exact (card_le_card hs).trans hle
      have hlt := card_lt_card (show S ⊂ I from ⟨hs,fun h => hiS (h hi)⟩)
      have hle := card_le_card hh
      rw [card_map] at hle
      omega
    simp [not_nonempty_iff_eq_empty.mp hn]
  intro hz
  apply hn
  apply (correct_zero W _ _).mp (hw _ _ h) x hx
  intro j hj
  rcases mem_insert.mp hj with rfl|hm
  · exact congrFun hz l
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hm
  exact he _ ha

theorem fold_mds (W : Fin t ⊕ Fin g → Fin k → K) (hw : pyramid W)
    (hH : ∀ l, nz (W (.inr l)) = univ) (hL : ∀ i, ∃ l, W (.inl l) i ≠ 0)
    (hq : 2^(k+g) < Fintype.card K) :
    ∃ a, distAtLeast (sysGen (baseCheck (folded W a) (tailCols W))) (g+2) := by
  let H := tailCols W
  let D := (univ : Finset (Finset (Fin k) × Finset (Fin g))).filter
    (fun s => s.1.card = s.2.card+1 ∧ ¬ corrects H s.1 s.2)
  have hD : D.card < Fintype.card K := by
    apply lt_of_le_of_lt (card_le_univ _)
    rwa [Fintype.card_prod,Fintype.card_finset,Fintype.card_finset,Fintype.card_fin,
      Fintype.card_fin,← pow_add]
  have ex (s) (hs : s ∈ D) :
      ∃ x : Fin k → K, nz x ⊆ s.1 ∧ (∀ j ∈ s.2, enc H x j = 0) ∧
        (fun l => W (.inl l) ⬝ᵥ x) ≠ 0 := by
    obtain ⟨hc,hn⟩ := (mem_filter.mp hs).2
    rw [correct_zero] at hn
    push Not at hn
    obtain ⟨x,hx,he,hne⟩ := hn
    exact ⟨x,hx,he,fold_detect W hw hH hL _ _ hc x hx he hne⟩
  choose! x hx he hne using ex
  let f := fun s => dotProductEquiv K (Fin t) (fun l => W (.inl l) ⬝ᵥ x s)
  have hf (s) (hs : s ∈ D) : f s ≠ 0 :=
    fun h => hne s hs ((dotProductEquiv K (Fin t)).map_eq_zero_iff.mp h)
  obtain ⟨a,ha⟩ := avoid_zeros D f hf hD
  refine ⟨a,?_⟩
  intro y hy
  rw [base_weight]
  let I := nz y
  let J := (nz (enc H y))ᶜ
  have hz (j) (hj : j ∈ J) : enc H y j = 0 :=
    not_ne_iff.mp (mt mem_nz.mpr (mem_compl.mp hj))
  have hn : ¬corrects H I J := fun h => hy ((correct_zero _ _ _).mp h y Subset.rfl hz)
  have hlt : J.card < I.card := lt_of_not_ge (fun h => hn (tail_correct W hw hH I J h))
  have hj : J.card = g - (nz (enc H y)).card := by rw [show J = _ from rfl,card_compl,Fintype.card_fin]
  change g+2 ≤ I.card + (bitwt (folded W a ⬝ᵥ y) + (nz (enc H y)).card)
  by_cases hc : I.card = J.card+1
  · have hs : (I,J) ∈ D := mem_filter.mpr ⟨mem_univ _,hc,hn⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
    have hv : folded W a ⬝ᵥ x (I,J) ≠ 0 := by
      rw [folded,sum_dotProduct]
      simp only [smul_dotProduct,smul_eq_mul]
      change a ⬝ᵥ (fun l => W (.inl l) ⬝ᵥ x (I,J)) ≠ 0
      rw [dotProduct_comm]
      exact ha _ hs
    have hnz : folded W a ⬝ᵥ y ≠ 0 := fun h => hy (one_pivot H
      (tail_correct W hw hH (I.erase i) J (by rw [card_erase_of_mem hi];omega))
      (hx _ hs) (he _ hs) hv Subset.rfl hz h)
    rw [b_ne hnz]
    omega
  omega

omit [Fintype K] in
theorem folded_portion (W : Fin t ⊕ Fin g → Fin k → K) (β : Fin k → Fin t)
    (hb : ∀ l, nz (W (.inl l)) = chunk β l) (a : Fin t → K) (l : Fin t) :
    portion (folded W a) β l = a l • W (.inl l) := by
  ext i
  have h0 (j : Fin t) (h : β i ≠ j) : W (.inl j) i = 0 := by
    by_contra hn
    have hh := mem_nz.mpr hn
    rw [hb,chunk,mem_filter] at hh
    exact h hh.2
  by_cases h : β i = l
  · subst l
    rw [portion,ite_eq_left rfl,folded,Finset.sum_apply,sum_eq_single (β i)]
    · intro j _ hn
      simp [h0 j hn.symm]
    simp
  simp [portion,h,h0 l h]

def largeFieldCost : Prop :=
  ∀ (k r g : ℕ), 0 < k → 0 < r → 0 < g → ∃ N : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    N < Fintype.card K →
    ∃ (p : Fin k → K) (H : Fin g → Fin k → K) (β : Fin k → Fin (k ⌈/⌉ r)),
      (∀ l, (chunk β l).card ≤ r) ∧ isCode (sysGen (baseCheck p H)) (g+2) ∧
      ∀ j, atCost (sysGen (splitCheck p H β)) (.inr (.inr j)) k

theorem largeFieldCost_proof : largeFieldCost := by
  intro k r g hk hr hg
  let t := k ⌈/⌉ r
  obtain ⟨β,hb⟩ := make_chunks k r hr
  let G : Fin t ⊕ Fin g → Finset (Fin k) := Sum.elim (chunk β) (fun _ => univ)
  refine ⟨max (2^(k+Fintype.card (Fin t ⊕ Fin g))) (2^(k+g)),?_⟩
  intro K f fk hq
  obtain ⟨W,hs,hw,_⟩ := matrix_with_shape G (lt_of_le_of_lt (le_max_left _ _) hq)
  have hH : ∀ j, nz (W (.inr j)) = univ := fun j => hs (.inr j)
  have hL : ∀ i, ∃ l, W (.inl l) i ≠ 0 := by
    intro i
    exact ⟨β i,mem_nz.mp (by rw [hs];exact mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩
  obtain ⟨a,hd⟩ := fold_mds W hw hH hL (lt_of_le_of_lt (le_max_right _ _) hq)
  let p := folded W a
  let H := tailCols W
  let F := sysGen (splitCheck p H β)
  refine ⟨p,H,β,hb,⟨hk,by omega,full_of_dist _ (by omega) hd,hd⟩,?_⟩
  intro j
  have hcard : (nz (W (.inr j))).card = k := by rw [hH,card_univ,Fintype.card_fin]
  refine ⟨?_,?_⟩
  · have hr := degree_upper (splitCheck p H β) (.inr j)
    rw [show (nz (splitCheck p H β (.inr j))).card = k from hcard] at hr
    exact hr
  intro s hh
  rw [← hcard]
  apply degree_lower W hw
  obtain ⟨R,hj,hc,hv⟩ := hh
  refine ⟨R,hj,hc,?_⟩
  have hl : space F R ≤ space (sysGen W) R := by
    apply (space_le F).mpr
    rintro (i|i|i) hi
    · exact mem_space (sysGen W) hi
    · change portion (folded W a) β i ∈ _
      rw [folded_portion W β (fun l => hs (.inl l))]
      exact Submodule.smul_mem _ _ (mem_space (sysGen W) hi)
    exact mem_space (sysGen W) hi
  exact hl hv

def simultaneous_cost : Prop :=
  (∀ (k r g : ℕ), 0 < k → 0 < r → 0 < g → ∀ (K : Type) [Field K] [Fintype K]
    (p : Fin k → K) (H : Fin g → Fin k → K) (β : Fin k → Fin (k ⌈/⌉ r)),
    (∀ l, (chunk β l).card ≤ r) → isCode (sysGen (baseCheck p H)) (g+2) →
    ∀ j, recover (sysGen (splitCheck p H β)) (.inr (.inr j)) k) ∧
  (∃ (k r g : ℕ) (K : Type) (_ : Field K) (_ : Fintype K)
    (p : Fin k → K) (H : Fin g → Fin k → K) (β : Fin k → Fin (k ⌈/⌉ r)),
    0 < r ∧ r < k ∧ 0 < g ∧ (∀ l, (chunk β l).card ≤ r) ∧
      isCode (sysGen (baseCheck p H)) (g+2) ∧
      ∀ j, atCost (sysGen (splitCheck p H β)) (.inr (.inr j)) k)

theorem prove_simultaneous_cost : simultaneous_cost := by
  constructor
  · intro k r g _ _ _ K f fk p H β _ _ j
    obtain ⟨T,ht,hc,h⟩ := degree_upper (splitCheck p H β) (.inr j)
    exact ⟨T,ht,hc.trans (by simpa using card_le_univ (nz (splitCheck p H β (.inr j)))),h⟩
  obtain ⟨N,hN⟩ := largeFieldCost_proof 4 2 2 (by decide) (by decide) (by decide)
  obtain ⟨m,hm,hp⟩ := Nat.exists_infinite_primes (N+1)
  let _ : Fact m.Prime := ⟨hp⟩
  obtain ⟨p,H,β,he⟩ := hN (ZMod m) (by rw [ZMod.card];omega)
  exact ⟨4,2,2,ZMod m,inferInstance,inferInstance,p,H,β,by decide,by decide,by decide,he⟩

def claim_55 : Prop :=
  (∀ (k r g : ℕ), 0 < k → 0 < r → 0 < g → ∀ (K : Type) [Field K] [Fintype K]
    (p : Fin k → K) (H : Fin g → Fin k → K) (β : Fin k → Fin (k ⌈/⌉ r)),
    (∀ l, (chunk β l).card ≤ r) → isCode (sysGen (baseCheck p H)) (g+2) →
    ∀ j, recover (sysGen (splitCheck p H β)) (.inr (.inr j)) k) ∧
  (∃ (k r g : ℕ) (K : Type) (_ : Field K) (_ : Fintype K)
    (p : Fin k → K) (H : Fin g → Fin k → K) (β : Fin k → Fin (k ⌈/⌉ r)),
    0 < k ∧ 0 < r ∧ 0 < g ∧ (∀ l, (chunk β l).card ≤ r) ∧
      isCode (sysGen (baseCheck p H)) (g+2) ∧
      ∃ j, atCost (sysGen (splitCheck p H β)) (.inr (.inr j)) k)

theorem prove_claim_55 : claim_55 := by
  refine ⟨prove_simultaneous_cost.1,?_⟩
  obtain ⟨k,r,g,K,f,fk,p,H,β,hr,hk,hg,hb,hc,ht⟩ := prove_simultaneous_cost.2
  exact ⟨k,r,g,K,f,fk,p,H,β,hr.trans hk,hr,hg,hb,hc,⟨0,hg⟩,ht _⟩

def claim_56 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k r t g : ℕ) (p : Fin k → K)
    (H : Fin g → Fin k → K) (β : Fin k → Fin t),
    0 < r → r < k → r ∣ k → t = k ⌈/⌉ r → (∀ l, (chunk β l).card ≤ r) →
    isCode (sysGen (baseCheck p H)) (g+2) →
    canonical (sysGen (splitCheck p H β)) Function.Embedding.inl r (g+2)

theorem prove_claim_56 : claim_56 := by
  intro K f fk k r t g p H β hr hlt hv ht hb hc
  rw [ceil_eq_of_dvd hr hv] at ht
  have hsum : ∑ i, (chunk β i).card = ∑ _i : Fin t, r := by
    simp only [chunk,sum_card_fiberwise_eq_card_filter]
    simp [ht,Nat.div_mul_cancel hv]
  have hcard := (sum_eq_sum_iff_of_le (fun l _ => hb l)).mp hsum
  let F := sysGen (splitCheck p H β)
  let e : Fin t ↪ Fin k ⊕ (Fin t ⊕ Fin g) := Function.Embedding.inl.trans Function.Embedding.inr
  let z : Fin g ↪ Fin k ⊕ (Fin t ⊕ Fin g) := Function.Embedding.inr.trans Function.Embedding.inr
  have hs (l : Fin t) : nz (F (e l)) = chunk β l := by
    ext i
    rw [mem_nz,chunk,mem_filter]
    change portion p β l i ≠ 0 ↔ _
    simp [portion,(base_full hc.2.2.2 i).1]
  refine ⟨fun _ => rfl,univ.map e,univ.map z,?_,by simp [ht],by simp,?_,?_,?_,?_⟩
  · refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_,?_⟩
    · rintro i hi hj
      obtain ⟨j,_,rfl⟩ := mem_map.mp hj
      simp [units,e] at hi
    · rintro i hi hj
      obtain ⟨j,_,rfl⟩ := mem_map.mp hj
      simp [units,z] at hi
    · rintro i hi hj
      obtain ⟨j,_,rfl⟩ := mem_map.mp hj
      simp [z,e] at hi
    apply eq_univ_of_forall
    rintro (i|i|i)
    · exact mem_union_left _ (mem_union_left _ (unit_mem Function.Embedding.inl i))
    · exact mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
    exact mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact congrArg card (hs j) |>.trans (hcard _ (mem_univ _))
  · intro i hi j hj hn
    obtain ⟨u,_,rfl⟩ := mem_map.mp hi
    obtain ⟨v,_,rfl⟩ := mem_map.mp hj
    change Disjoint (nz (F (e u))) (nz (F (e v)))
    rw [hs,hs]
    refine disjoint_left.mpr fun l hu hv => hn (congrArg e ?_)
    exact (mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2
  · refine eq_univ_of_forall fun i => mem_biUnion.mpr ⟨e (β i),
      mem_map.mpr ⟨_,mem_univ _,rfl⟩,?_⟩
    exact (hs (β i)).symm ▸ (show i ∈ chunk β (β i) from mem_filter.mpr ⟨mem_univ _,rfl⟩)
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  change (nz (H j)).card = k
  have he : nz (H j) = univ :=
    eq_univ_of_forall fun l => mem_nz.mpr ((base_full hc.2.2.2 l).2 j)
  rw [he,card_univ,Fintype.card_fin]

theorem parityFloor_cast {n d : ℕ} (hp : smallParams k r d n) (hd : 3 ≤ d) :
    (parityFloor k r d : ℤ) = (k : ℤ) - ((k/r : ℕ) - (1:ℤ))*(d-3:ℤ) := by
  obtain ⟨⟨hr,hv,hl,_⟩,he⟩ := hp
  have ht : 1 ≤ k/r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have h : (k/r-1)*(d-3) ≤ k :=
    (Nat.mul_le_mul (Nat.sub_le _ _) (show d-3 ≤ r by omega)).trans_eq (Nat.div_mul_cancel hv)
  rw [parityFloor,Nat.cast_sub h,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_sub hd]
  norm_num

theorem prove_claim_11 : claim_11 := by
  intro K f fk ι fi di k C d r hc _ hp B hs
  have hi := sys_info C hs
  obtain ⟨_,_,hd,hh⟩ := count_edges C hc hi hp
  refine ⟨light C B r,(shortSet C r)ᶜ,split3 C hs,light_card C hs hc hp,by omega,
    fun i hil => cost_low C hc hi hp.1 (mem_sdiff.mp hil).1,?_⟩
  intro i hui
  obtain ⟨s,hs'⟩ := min_cost C (prove_claim_2 K ι k C d hd hc i).2
  obtain ⟨R,hni,hR,hrec⟩ := hs'.1
  have hpos := card_pos.mpr (show (shortSet C r)ᶜ.Nonempty from ⟨i,hui⟩)
  refine ⟨s,hs',?_⟩
  rw [← parityFloor_cast hp (by omega)]
  exact_mod_cast (outside_cost C hc hi hp (mem_compl.mp hui) hni hrec).trans hR

def claim_57 : Prop :=
  ∀ n k r d : ℕ, structural k r d n → 2 ≤ d →
    (∃ (K : Type) (_ : Field K) (_ : Fintype K) (J : Type) (_ : Fintype J) (_ : DecidableEq J),
      Fintype.card J = n ∧ ∃ (F : J → Fin k → K) (B : Fin k ↪ J), isCode F d ∧ exactDist F d ∧ systematicInfo F B r) →
    (∀ (K : Type) [Field K] [Fintype K] (J : Type) [Fintype J] [DecidableEq J],
      Fintype.card J = n → ∀ (F : J → Fin k → K) (B : Fin k ↪ J),
      isCode F d → exactDist F d → systematicInfo F B r → canonical F B r d) →
    r < d+3

theorem refute_claim_57 : ¬ claim_57 := by
  intro h
  have hp : structural 12 6 3 15 := by unfold structural;decide
  apply (by decide : ¬6 < 3+3)
  apply h 15 12 6 3 hp (by decide)
  · obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (12*15^12+1)
    let _ : Fact p.Prime := ⟨hq⟩
    obtain ⟨J,fi,di,hn,F,B,_,_,hc,he,hs,_⟩ :=
      prove_claim_16 (ZMod p) 12 6 3 15 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by rwa [ZMod.card])
    exact ⟨ZMod p,inferInstance,inferInstance,J,fi,di,hn,F,B,hc,he,hs⟩
  intro K f fk J fi di hn F B hc he hs
  obtain ⟨hb,L,H,hp',hl,hh,hz⟩ :=
    prove_claim_10 K J 12 F 3 6 hc he (by rw [hn];exact ⟨hp,by decide⟩) B hs
  exact ⟨hb,L,H,hp',hl,by omega,hz⟩

def claim_58 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (C : ι → Fin k → K), ∀ d r, isCode C d → info C r → 0 < r →
      (∀ S, rk C S + 2 ≤ k → ∃ T, edge C r T ∧ ∃ i ∈ T, i ∉ S) ∧
      ∃ S : Finset ι, rk C S = k-1 ∧ k + k ⌈/⌉ r ≤ S.card+2 ∧ S.card+d ≤ Fintype.card ι

theorem prove_claim_58 : claim_58 := by
  intro K f fk ι fi di k C d r hc hi hr
  have hk := hc.1
  constructor
  · intro S hs
    obtain ⟨T,ht,i,hj,hn⟩ := step_available C hi (show rk C S < k by omega)
    exact ⟨T,ht,i,hj,fun h => hn (mem_space C h)⟩
  have ht : rk C ∅ + (k-1)/r*r < k := by
    rw [rk_empty,zero_add]
    have := Nat.div_mul_le_self (k-1) r
    omega
  obtain ⟨U,_,hu,hw⟩ := grow_deps C hi ∅ _ ht
  rw [rk_empty,card_empty] at hw
  have hf := hc.2.2.1
  obtain ⟨S,_,_,hs,hS⟩ := extend_rk C (subset_univ U) (m := k-1) (by omega) (by omega)
  have he := ceil_succ (a := k-1) hr
  rw [Nat.sub_add_cancel hk] at he
  exact ⟨S,by omega,by omega,(distance_iff C _).mp hc.2.2.2 _ (by omega)⟩

def claim_59 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (t r : ℕ) (p a b : Fin r → K), 0 < r → mds3 p a b →
    let F := glue p a b t
    (∀ i j, recover F (.inl (i,j)) r) ∧
    (∀ i, recover F (.inr (.inl i)) r) ∧
    (∀ z, recover F (.inr (.inr z)) (t*r-t+1)) ∧
    (∀ j : Fin r, ∃ (α : Fin r → K) (c : K), c ≠ 0 ∧ (∀ l, l ≠ j → α l ≠ 0) ∧
      ∀ y : Fin t → Fin r → K, a ⬝ᵥ ∑ i, y i =
        (∑ l ∈ univ.erase j, ∑ i, α l * y i l) + c * (b ⬝ᵥ ∑ i, y i))

theorem prove_claim_59 : claim_59 := by
  intro K f fk t r p a b hr hm F
  refine ⟨leaf_recover hm,local_recover p a b,global_recover hm t ⟨0,hr⟩,?_⟩
  intro j
  obtain ⟨α,c,hc,ha,he⟩ := (mds_expansion K r p a b hm).2.2.2 j
  refine ⟨α,c,hc,ha,?_⟩
  intro y
  rw [he,add_dotProduct,sum_dotProduct,smul_dotProduct,smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro l _
  simp [smul_dotProduct,single_dotProduct,Finset.sum_apply,Finset.mul_sum]

end Audit.A3748
