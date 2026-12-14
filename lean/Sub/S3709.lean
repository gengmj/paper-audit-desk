import Audit.A3613

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3709

open Finset Polynomial
open scoped Classical
open Audit.A3613

variable {V : Type} {d a j k : ℕ}

/- A coefficient bound for the whole admissible range of set sizes.
   In a residual graph on a+h vertices with maximum degree at most d
   and at least d*h edges, removing a vertex of degree y and all its
   neighbors changes (a,h) to (a-1,h-y). At h=jd the comparison
   polynomial has j complete bipartite blocks and a-jd free vertices. -/

noncomputable def blockP (d : ℕ) : ℝ[X] := 2 * (1+X)^d - 1

noncomputable def modelP (d a j : ℕ) : ℝ[X] := (1+X)^(a-j*d) * blockP d ^ j

noncomputable def nodeN (d a j k : ℕ) : ℝ := (modelP d a j).coeff k

noncomputable def jumpN (d a j k : ℕ) : ℝ := nodeN d a (j+1) k - nodeN d a j k

noncomputable def backN (d a j k : ℕ) : ℝ := jumpN d a (j-1) k

noncomputable def aheadN (d a j k : ℕ) : ℝ :=
  if (j+1)*d ≤ a then jumpN d a j k else 2 * backN d a j k

noncomputable def stripN (d a j : ℕ) (u : ℝ) (k : ℕ) : ℝ :=
  nodeN d a j k + u/d * aheadN d a j k

def coeffPos (P : ℝ[X]) := ∀ k, 0 ≤ P.coeff k

theorem coeffPos.mul {P Q : ℝ[X]} (hp : coeffPos P) (hq : coeffPos Q) : coeffPos (P*Q) := by
  intro n
  rw [coeff_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (hp _) (hq _)

theorem coeffPos.pow {P : ℝ[X]} (hp : coeffPos P) (n : ℕ) : coeffPos (P^n) := by
  induction n with
  | zero =>
    intro i
    rw [pow_zero,Polynomial.coeff_one]
    split <;> norm_num
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem slots_pos (n : ℕ) : coeffPos ((1+X)^n) := by
  intro k
  rw [coeff_one_add_X_pow]
  positivity

theorem surplus_pos (d : ℕ) : coeffPos ((1+X)^d-1) := by
  intro k
  rw [coeff_sub,coeff_one_add_X_pow,Polynomial.coeff_one]
  by_cases h : k=0
  · simp [h]
  rw [ite_eq_right h,sub_zero]
  positivity

theorem block_pos (d : ℕ) : coeffPos (blockP d) := by
  have h : blockP d = (1+X)^d + ((1+X)^d-1) := by unfold blockP; ring
  intro k
  rw [h,coeff_add]
  exact add_nonneg (slots_pos d k) (surplus_pos d k)

theorem node_zero (d a k : ℕ) : nodeN d a 0 k = (a.choose k:ℝ) := by
  simp [nodeN,modelP,coeff_one_add_X_pow]

theorem node_const (d a j : ℕ) : nodeN d a j 0 = 1 := by
  rw [nodeN,coeff_zero_eq_eval_zero]
  norm_num [modelP,blockP]

theorem jump_const (d a j : ℕ) : jumpN d a j 0 = 0 := by
  simp [jumpN,node_const]

theorem strip_const (d a j : ℕ) (u : ℝ) : stripN d a j u 0 = 1 := by
  simp [stripN,aheadN,backN,jump_const,node_const]

theorem jump_formula (h : (j+1)*d ≤ a) (k : ℕ) :
    jumpN d a j k =
      (((1+X)^(a-(j+1)*d) * blockP d ^ j)*((1+X)^d-1)).coeff k := by
  have he : a-j*d = a-(j+1)*d+d := by rw [add_mul,one_mul] at h ⊢; omega
  rw [jumpN,nodeN,nodeN,← coeff_sub]
  apply congrArg (fun p : ℝ[X] => p.coeff k)
  unfold modelP
  rw [he,pow_add,pow_succ,blockP]
  ring

theorem jump_nn (h : (j+1)*d ≤ a) (k : ℕ) : 0 ≤ jumpN d a j k := by
  rw [jump_formula h]
  exact ((slots_pos _).mul ((block_pos d).pow j) |>.mul (surplus_pos d)) k

theorem jump_limit (h : (j+1)*d ≤ a) (k : ℕ) :
    jumpN d a j k ≤ nodeN d a j k := by
  have he : a-j*d = a-(j+1)*d+d := by rw [add_mul,one_mul] at h ⊢; omega
  rw [jump_formula h,nodeN,modelP,he,pow_add,← sub_nonneg,← coeff_sub]
  have he' : (1+X)^(a-(j+1)*d)*(1+X)^d*blockP d^j -
      (1+X)^(a-(j+1)*d)*blockP d^j*((1+X)^d-1) = (1+X)^(a-(j+1)*d)*blockP d^j := by ring
  rw [he']
  exact ((slots_pos _).mul ((block_pos d).pow j)) k

theorem jump_growth (h : (j+1+1)*d ≤ a) (k : ℕ) :
    jumpN d a j k ≤ jumpN d a (j+1) k ∧
    jumpN d a (j+1) k ≤ 2 * jumpN d a j k := by
  have h1 : (j+1)*d ≤ a := by rw [add_mul,one_mul] at h; omega
  have he : a-(j+1)*d = a-(j+1+1)*d+d := by rw [add_mul (j+1),one_mul] at h ⊢; omega
  let W : ℝ[X] := (1+X)^(a-(j+1+1)*d)*blockP d^j*((1+X)^d-1)
  have hw : coeffPos W := ((slots_pos _).mul ((block_pos d).pow j)).mul (surplus_pos d)
  have hA : jumpN d a j k = (W*(1+X)^d).coeff k := by
    rw [jump_formula h1,he,pow_add]
    apply congrArg (fun p : ℝ[X] => p.coeff k)
    unfold W
    ring
  have hB : jumpN d a (j+1) k = (W*blockP d).coeff k := by
    rw [jump_formula h,pow_succ (blockP d)]
    apply congrArg (fun p : ℝ[X] => p.coeff k)
    unfold W
    ring
  rw [hA,hB]
  constructor
  · rw [← sub_nonneg,← coeff_sub,
      show W*blockP d-W*(1+X)^d = W*((1+X)^d-1) by unfold blockP;ring]
    exact (hw.mul (surplus_pos d)) k
  · rw [← sub_nonneg,two_mul,← coeff_add,← coeff_sub,
      show W*(1+X)^d+W*(1+X)^d-W*blockP d = W by unfold blockP;ring]
    exact hw k

theorem back_nn (ha : d ≤ a) (hj : j*d ≤ a) (k : ℕ) : 0 ≤ backN d a j k := by
  cases j with
  | zero => simpa [backN] using jump_nn (j:=0) (a:=a) (d:=d) (by simpa) k
  | succ j => exact jump_nn hj k

theorem slopes (ha : d ≤ a) (hj : j*d ≤ a) (k : ℕ) :
    backN d a j k ≤ aheadN d a j k ∧ aheadN d a j k ≤ 2 * backN d a j k := by
  rw [aheadN]
  split
  next h =>
    cases j with
    | zero => exact ⟨le_rfl,by simpa only [backN,Nat.zero_sub] using
        (show jumpN d a 0 k ≤ 2 * jumpN d a 0 k by linarith [jump_nn h k])⟩
    | succ j => exact jump_growth h k
  next _ => exact ⟨by linarith [back_nn ha hj k],le_rfl⟩

theorem ahead_nn (ha : d ≤ a) (hj : j*d ≤ a) (k : ℕ) :
    0 ≤ aheadN d a j k := (back_nn ha hj k).trans (slopes ha hj k).1

theorem strip_end (hd : 0 < d) (hj : (j+1)*d ≤ a) (k : ℕ) :
    stripN d a j d k = nodeN d a (j+1) k := by
  rw [stripN,aheadN,ite_eq_left hj,div_self (by positivity),one_mul,jumpN]
  ring

theorem node_step (ha : j*d ≤ a+1) (hd : 0 < d) (k : ℕ) :
    ((k:ℝ)+1) * nodeN d (a+1) j (k+1) =
      ((a:ℝ)+1-j*d) * nodeN d a j k +
        2*((j:ℝ)*d)*(nodeN d a j k - backN d a j k) := by
  have hd' : derivative (blockP d) = C (2*(d:ℝ)) * (1+X)^(d-1) := by
    simp only [blockP,map_sub,derivative_mul,derivative_ofNat,derivative_one,derivative_pow,
      map_add,derivative_X,map_mul,C_ofNat]
    ring
  have h1 : derivative ((1+X : ℝ[X])^(a+1-j*d)) * blockP d^j =
      C ((a:ℝ)+1-j*d) * modelP d a j := by
    rw [derivative_pow,map_add,derivative_one,derivative_X,zero_add,mul_one,
      Nat.cast_sub ha,Nat.cast_add_one,Nat.cast_mul,show a+1-j*d-1 = a-j*d by omega,
      modelP,mul_assoc]
  have h2 : ((1+X) : ℝ[X])^(a+1-j*d) * derivative (blockP d^j) =
      C (2*((j:ℝ)*d)) * modelP d a (j-1) := by
    cases j with
    | zero => simp
    | succ j =>
      have ht : (a+1-(j+1)*d)+(d-1) = a-j*d := by rw [add_mul,one_mul] at ha ⊢;omega
      rw [derivative_pow,hd',modelP,Nat.add_sub_cancel,← ht,pow_add]
      simp only [map_mul,C_ofNat]
      ring
  have he : derivative (modelP d (a+1) j) =
      C ((a:ℝ)+1-j*d) * modelP d a j + C (2*((j:ℝ)*d)) * modelP d a (j-1) := by
    unfold modelP at h1 h2 ⊢
    rw [derivative_mul,h1,h2]
  rw [nodeN,mul_comm,← coeff_derivative,he,coeff_add,coeff_C_mul,coeff_C_mul]
  cases j with
  | zero => simp [nodeN]
  | succ j =>
    change _ = _ * nodeN d a (j+1) k + _ * (nodeN d a (j+1) k - jumpN d a j k)
    rw [jumpN,sub_sub_cancel]
    rfl

theorem node_next (ha : (j+1)*d ≤ a+1) (hd : 0 < d) (k : ℕ) :
    ((k:ℝ)+1) * nodeN d (a+1) (j+1) (k+1) =
      ((a:ℝ)+1-(j*d+d)) * (nodeN d a j k + aheadN d a j k) +
        2*((j:ℝ)*d+d)*nodeN d a j k := by
  rw [node_step ha hd,show backN d a (j+1) k = jumpN d a j k from rfl,
    jumpN,sub_sub_cancel,Nat.cast_add_one,add_mul,one_mul]
  rcases ha.eq_or_lt with he | he
  · have h : (j:ℝ)*d+d = (a:ℝ)+1 := by
      rw [add_mul,one_mul] at he
      exact_mod_cast he
    rw [h,sub_self,zero_mul,zero_mul]
  · rw [aheadN,ite_eq_left (Nat.le_of_lt_succ he),jumpN,add_sub_cancel]

theorem interp_step (A D z u R N N' c g p : ℝ) (hd : 0 < D) (hu : 0 ≤ u) (hu' : u ≤ D)
    (hp : p ≤ 2*g)
    (h0 : R*N = (A-z)*c+2*z*(c-g)) (h1 : R*N' = (A-(z+D))*(c+p)+2*(z+D)*c) :
    (A-(z+u))*(c+u/D*p)+2*(z+u)*(c-g+u/D*g) ≤ R*(N+u/D*(N'-N)) := by
  have hpos : 0 ≤ u/D*(D-u)*(2*g-p) :=
    mul_nonneg (mul_nonneg (div_nonneg hu hd.le) (sub_nonneg.mpr hu')) (sub_nonneg.mpr hp)
  apply sub_nonneg.mp
  refine hpos.trans_eq ?_
  rw [show R*(N+u/D*(N'-N)) = R*N+u/D*(R*N'-R*N) by ring,h0,h1]
  field_simp
  ring

theorem extrap_step (A D z u R N N' c b h : ℝ) (hd : 0 < D) (hu : 0 ≤ u) (hz : D ≤ z)
    (hp : c-b ≤ 2*h) (hb : c-b ≤ b)
    (h0 : R*N = (A-z)*c+2*z*(c-(c-b))) (h1 : R*N' = (A-(z-D))*b+2*(z-D)*(b-h)) :
    (A-(z+u))*(c+u/D*(2*(c-b)))+2*(z+u)*(c-(c-b)+u/D*(c-b)) ≤
      R*(N+u/D*(2*(N-N'))) := by
  have hpos : 0 ≤ u/D*(D*(b-(c-b))+2*(z-D)*(2*h-(c-b))) :=
    mul_nonneg (div_nonneg hu hd.le) (add_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hb))
      (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hz)) (sub_nonneg.mpr hp)))
  apply sub_nonneg.mp
  refine hpos.trans_eq ?_
  rw [show R*(N+u/D*(2*(N-N'))) = R*N+u/D*(2*(R*N-R*N')) by ring,h0,h1]
  field_simp
  ring

theorem strip_step (hd : 0 < d) (ha : d ≤ a) (hj : j*d ≤ a)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ d) (k : ℕ) :
    let h := (j:ℝ)*d+u
    ((a:ℝ)+1-h)*stripN d a j u k +
      2*h*(nodeN d a j k - backN d a j k + u/d*backN d a j k) ≤
      ((k:ℝ)+1)*stripN d (a+1) j u (k+1) := by
  dsimp only [stripN]
  have h0 := node_step (Nat.le_succ_of_le hj) hd k
  have hdd : (0:ℝ)< d := by exact_mod_cast hd
  by_cases h : (j+1)*d ≤ a+1
  · rw [show aheadN d (a+1) j (k+1) = _ from ite_eq_left h]
    exact interp_step _ _ _ _ _ _ _ _ _ _ hdd hu hu' (slopes ha hj k).2
      h0 (node_next h hd k)
  cases j with
  | zero => simp at h; omega
  | succ j =>
    have h' : ¬ (j+1+1)*d ≤ a := fun hh => h (Nat.le_succ_of_le hh)
    have hj' : j*d ≤ a := by rw [add_mul,one_mul] at hj; omega
    have hs := (slopes ha hj' k).2
    rw [aheadN,ite_eq_right h',aheadN,ite_eq_right h]
    rw [aheadN,ite_eq_left hj] at hs
    have h1 := node_step (Nat.le_succ_of_le hj') hd k
    have hz : (↑(j+1:ℕ):ℝ)*d-d = j*d := by push_cast;ring
    rw [← hz] at h1
    exact extrap_step _ _ _ _ _ _ _ _ _ _ hdd hu (by push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) j])
      hs (jump_limit hj k) h0 h1

/- Induced subgraphs and the degree-sum invariant. -/
noncomputable def nearV (G : SimpleGraph V) (S : Finset V) (i : V) : Finset V :=
  S.filter (G.Adj i)

noncomputable def remV (G : SimpleGraph V) (S : Finset V) (i : V) : Finset V :=
  (S \ nearV G S i).erase i

noncomputable def degV (G : SimpleGraph V) (S : Finset V) (i : V) : ℝ :=
  (nearV G S i).card

noncomputable def arcs (G : SimpleGraph V) (S T : Finset V) : ℝ :=
  ∑ i ∈ S, degV G T i

def admiss (G : SimpleGraph V) (d a : ℕ) (S : Finset V) : Prop :=
  (∀ i ∈ S, (nearV G S i).card ≤ d) ∧
    2*(d:ℝ)*((S.card:ℝ)-a) ≤ arcs G S S

variable {G : SimpleGraph V} {S T : Finset V} {i : V}

theorem near_sub (G : SimpleGraph V) (S : Finset V) (i : V) : nearV G S i ⊆ S :=
  filter_subset _ _

theorem mem_rem {v : V} : v ∈ remV G S i ↔ v ≠ i ∧ v ∈ S ∧ ¬G.Adj i v := by
  simp [remV,nearV]
  tauto

theorem rem_sub (G : SimpleGraph V) (S : Finset V) (i : V) : remV G S i ⊆ S :=
  fun _ h => (mem_rem.mp h).2.1

theorem ne_rem (G : SimpleGraph V) (S : Finset V) (i : V) : i ∉ remV G S i :=
  fun h => (mem_rem.mp h).1 rfl

theorem rem_card (G : SimpleGraph V) (hi : i ∈ S) :
    ((remV G S i).card:ℝ) + degV G S i + 1 = S.card := by
  have hs := card_sdiff_add_card_eq_card (near_sub G S i)
  have he : i ∈ S \ nearV G S i := by simp [hi,nearV]
  have ht := card_erase_add_one he
  unfold remV degV
  exact_mod_cast (by omega : ((S \ nearV G S i).erase i).card+(nearV G S i).card+1=S.card)

theorem arcs_flip (G : SimpleGraph V) (S T : Finset V) : arcs G S T = arcs G T S := by
  simp only [arcs,degV,nearV,← sum_boole]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun v _ => by rw [G.adj_comm]

theorem arcs_diff (G : SimpleGraph V) (ht : T ⊆ S) (U : Finset V) :
    arcs G (S \ T) U + arcs G T U = arcs G S U :=
  sum_sdiff ht

theorem arcs_mono (ht : T ⊆ S) (U : Finset V) (G : SimpleGraph V) :
    arcs G T U ≤ arcs G S U :=
  sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.cast_nonneg _)

theorem arcs_loss (G : SimpleGraph V) (ht : T ⊆ S) :
    arcs G S S ≤ arcs G (S \ T) (S \ T) + 2 * arcs G T S := by
  have h := arcs_diff G ht (S \ T)
  rw [arcs_flip G S (S \ T)] at h
  have h' := arcs_mono (sdiff_subset (s:=S) (t:=T)) T G
  rw [arcs_flip G (S \ T) T,arcs_flip G S T] at h'
  linarith [arcs_diff G ht S]

theorem arcs_rem (G : SimpleGraph V) (S : Finset V) (i : V) :
    arcs G (S \ nearV G S i) (S \ nearV G S i) = arcs G (remV G S i) (remV G S i) := by
  let U := S \ nearV G S i
  have h : ∀ v ∈ U, ¬G.Adj i v := by
    intro v hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    exact fun hh => hn (mem_filter.mpr ⟨hv,hh⟩)
  have hz : nearV G U i = ∅ := eq_empty_of_forall_notMem fun v hv =>
    h v (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have he : ∀ v ∈ U, nearV G (remV G S i) v = nearV G U v := by
    intro v hv
    ext w
    by_cases hw : w = i
    · subst w
      simp [nearV,remV,show ¬G.Adj v i from fun hh => h v hv hh.symm]
    · simp [nearV,remV,U,hw]
  change arcs G U U = _
  unfold arcs degV
  refine Eq.trans ?_ (sum_congr (s₁:=remV G S i) rfl (g:=fun v => ((nearV G (remV G S i) v).card:ℝ))
    (f:=fun v => ((nearV G U v).card:ℝ)) (fun v hv => by rw [he v (mem_of_mem_erase hv)]))
  symm
  apply sum_subset (erase_subset i U)
  intro v hv hv'
  have hvi : v = i := by by_contra hn; exact hv' (mem_erase.mpr ⟨hn,hv⟩)
  simp [hvi,hz]

theorem arcs_cap (hs : admiss G d a S) (ht : T ⊆ S) : arcs G T S ≤ (T.card:ℝ)*d := by
  unfold arcs
  calc
    _ ≤ ∑ _i ∈ T, (d:ℝ) := sum_le_sum fun i hi => Nat.cast_le.mpr (hs.1 i (ht hi))
    _ = _ := by simp

theorem admiss_card (hd : 0 < d) (hs : admiss G d a S) : S.card ≤ 2*a := by
  have h := hs.2.trans (arcs_cap hs (Subset.refl _))
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have he : (S.card:ℝ) ≤ 2*a := by apply le_of_mul_le_mul_left _ hd'; linarith
  exact_mod_cast he

theorem admiss_rem (hs : admiss G d (a+1) S) (hi : i ∈ S) :
    admiss G d a (remV G S i) := by
  constructor
  · intro v hv
    exact (card_le_card (filter_subset_filter (G.Adj v) (rem_sub G S i))).trans
      (hs.1 v (rem_sub G S i hv))
  · have h := arcs_loss G (near_sub G S i)
    rw [arcs_rem] at h
    have hb : arcs G (nearV G S i) S ≤ degV G S i * d := arcs_cap hs (near_sub G S i)
    have hh := hs.2
    rw [Nat.cast_add_one] at hh
    linarith [congrArg (fun x : ℝ => 2*d*x) (rem_card G hi)]

theorem sum_rem_card (G : SimpleGraph V) (S : Finset V) :
    (∑ i ∈ S, ((remV G S i).card:ℝ)) =
      (S.card:ℝ) * ((S.card:ℝ)-1) - arcs G S S := by
  have h : ∀ i ∈ S, ((remV G S i).card:ℝ) = (S.card:ℝ)-1-degV G S i := by
    intro i hi
    linarith [rem_card G hi]
  rw [sum_congr rfl h,sum_sub_distrib,sum_const,nsmul_eq_mul,arcs]

theorem small_card_sum (hd : 0 < d) (ha : a+1 ≤ d) (hs : admiss G d (a+1) S) :
    (∑ i ∈ S, ((remV G S i).card:ℝ)) ≤ (S.card:ℝ)*a := by
  have htop : (S.card:ℝ) ≤ 2*d := by
    exact_mod_cast (admiss_card hd hs).trans (Nat.mul_le_mul_left 2 ha)
  rw [sum_rem_card]
  by_cases h : (S.card:ℝ) ≤ (a:ℝ)+1
  · have hz : 0 ≤ arcs G S S := sum_nonneg fun _ _ => Nat.cast_nonneg _
    nlinarith [Nat.cast_nonneg (α:=ℝ) S.card]
  · have hh := hs.2
    rw [Nat.cast_add_one] at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr htop) (sub_nonneg.mpr (le_of_not_ge h))]

/- Pointing an independent (k+1)-set and removing the marked point. -/
def indV (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ v ∈ I, ∀ w ∈ I, ¬G.Adj v w

noncomputable def layers (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Finset (Finset V) :=
  (S.powersetCard k).filter (indV G)

noncomputable def setsN (G : SimpleGraph V) (S : Finset V) (k : ℕ) : ℝ := (layers G S k).card

theorem layer_mem {I : Finset V} : I ∈ layers G S k ↔ (I ⊆ S ∧ I.card=k) ∧ indV G I := by
  rw [layers,mem_filter,mem_powersetCard]

theorem sets_zero (G : SimpleGraph V) (S : Finset V) : setsN G S 0 = 1 := by
  have h : indV G ∅ := by simp [indV]
  simp [setsN,layers,filter_singleton,h]

theorem sets_triv (G : SimpleGraph V) (S : Finset V) (k : ℕ) :
    setsN G S k ≤ (S.card.choose k:ℝ) := by
  unfold setsN layers
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_powersetCard _ _))

theorem layer_add (hi : i ∈ S) {I : Finset V} (hI : I ∈ layers G (remV G S i) k) :
    insert i I ∈ layers G S (k+1) := by
  obtain ⟨⟨ha,hb⟩,hc⟩ := layer_mem.mp hI
  have hn : i ∉ I := fun h => ne_rem G S i (ha h)
  refine layer_mem.mpr ⟨⟨insert_subset hi (ha.trans (rem_sub G S i)),
    (card_insert_of_notMem hn).trans (congrArg Nat.succ hb)⟩,?_⟩
  intro v hv w hw
  rcases mem_insert.mp hv with rfl|hv' <;> rcases mem_insert.mp hw with rfl|hw'
  · exact G.loopless.irrefl _
  · exact (mem_rem.mp (ha hw')).2.2
  · exact fun h => (mem_rem.mp (ha hv')).2.2 h.symm
  · exact hc v hv' w hw'

theorem layer_del {I : Finset V} (hI : I ∈ layers G S (k+1)) (hi : i ∈ I) :
    I.erase i ∈ layers G (remV G S i) k := by
  obtain ⟨⟨ha,hb⟩,hc⟩ := layer_mem.mp hI
  refine layer_mem.mpr ⟨⟨?_,by rw [card_erase_of_mem hi,hb,Nat.add_sub_cancel]⟩,
    fun v hv w hw => hc v (mem_of_mem_erase hv) w (mem_of_mem_erase hw)⟩
  intro v hv
  obtain ⟨hn,hv⟩ := mem_erase.mp hv
  exact mem_rem.mpr ⟨hn,ha hv,hc i hi v hv⟩

theorem count_step (G : SimpleGraph V) (S : Finset V) (k : ℕ) :
    ((k:ℝ)+1) * setsN G S (k+1) = ∑ i ∈ S, setsN G (remV G S i) k := by
  have he : ((layers G S (k+1)).sigma (fun I => I)).card =
      (S.sigma (fun i => layers G (remV G S i) k)).card := by
    refine card_bij' (fun p _ => ⟨p.2,p.1.erase p.2⟩) (fun p _ => ⟨insert p.1 p.2,p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨I,i⟩ hp
      obtain ⟨hI,hi⟩ := mem_sigma.mp hp
      rw [mem_sigma]
      exact ⟨(layer_mem.mp hI).1.1 hi,layer_del hI hi⟩
    · rintro ⟨i,I⟩ hp
      obtain ⟨hi,hI⟩ := mem_sigma.mp hp
      rw [mem_sigma]
      exact ⟨layer_add hi hI,mem_insert_self _ _⟩
    · rintro ⟨I,i⟩ hp
      simp only [insert_erase (show i ∈ I from (mem_sigma.mp hp).2)]
    · rintro ⟨i,I⟩ hp
      have hn : i ∉ I := fun h => ne_rem G S i ((layer_mem.mp (mem_sigma.mp hp).2).1.1 h)
      simp only [erase_insert hn]
  rw [card_sigma,card_sigma,sum_congr (s₂:=layers G S (k+1)) rfl
    (g:=fun _ => k+1) (fun _ h => (layer_mem.mp h).1.2),sum_const,smul_eq_mul,mul_comm] at he
  unfold setsN
  exact_mod_cast he

theorem choose_step (a k : ℕ) :
    ((a:ℝ)+1)*a.choose k = (((a+1).choose (k+1)):ℝ)*((k:ℝ)+1) := by
  exact_mod_cast Nat.add_one_mul_choose_eq a k

theorem small_bound (hd : 0 < d) (ha : a ≤ d) (hs : admiss G d a S) (k : ℕ) :
    (a:ℝ) * setsN G S (k+1) ≤ (S.card:ℝ) * (a.choose (k+1):ℝ) := by
  induction a generalizing S k with
  | zero => simp
  | succ a ih =>
    have h : ((k:ℝ)+1)*setsN G S (k+1) ≤ (S.card:ℝ) * (a.choose k:ℝ) := by
      rw [count_step]
      cases k with
      | zero => simp [sets_zero]
      | succ k =>
        by_cases h0 : a = 0
        · subst a
          have hz : ∀ i ∈ S, setsN G (remV G S i) (k+1) ≤ 0 := by
            intro i hi
            have hc := admiss_card hd (admiss_rem hs hi)
            refine (sets_triv _ _ _).trans ?_
            rw [show (remV G S i).card = 0 by omega]
            simp
          simpa using sum_nonpos hz
        have hpos : (0:ℝ) < a := by positivity
        apply le_of_mul_le_mul_left _ hpos
        rw [mul_sum]
        calc
          _ ≤ ∑ i ∈ S, ((remV G S i).card:ℝ)*(a.choose (k+1):ℝ) := by
            exact sum_le_sum fun i hi => ih (by omega) (admiss_rem hs hi) k
          _ ≤ (S.card:ℝ) * a * (a.choose (k+1):ℝ) := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (small_card_sum hd ha hs) (by positivity)
          _ = _ := by ring
    rw [Nat.cast_add_one]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < k+1 by positivity)
    calc
      _ = ((a:ℝ)+1)*(((k:ℝ)+1)*setsN G S (k+1)) := by ring
      _ ≤ ((a:ℝ)+1)*((S.card:ℝ)*(a.choose k:ℝ)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [mul_left_comm,choose_step]; ring

theorem jump_first (ha : d ≤ a) (k : ℕ) :
    jumpN d a 0 k = (a.choose k:ℝ) - ((a-d).choose k:ℝ) := by
  rw [jump_formula (by simpa),pow_zero,mul_one,zero_add,one_mul,mul_sub,mul_one,←pow_add,
    Nat.sub_add_cancel ha,coeff_sub,coeff_one_add_X_pow,coeff_one_add_X_pow]

theorem strip_base (hd : 0 < d) (hs : admiss G d d S) {u : ℕ} (hu : S.card = d+u) (k : ℕ) :
    setsN G S k ≤ stripN d d 0 u k := by
  cases k with
  | zero => rw [sets_zero,strip_const]
  | succ k =>
    have h := small_bound hd le_rfl hs k
    rw [hu,Nat.cast_add] at h
    rw [stripN,aheadN,ite_eq_left (by simp),node_zero,jump_first le_rfl]
    simp only [Nat.sub_self,Nat.choose_zero_succ,Nat.cast_zero,sub_zero]
    have hd' : (0:ℝ)<d := by exact_mod_cast hd
    apply le_of_mul_le_mul_left _ hd'
    exact h.trans_eq (by field_simp)

/- The binomial layer for h ≤ 0 lies under the chord between a-d and a. -/
theorem choose_tangent (b n k : ℕ) :
    (n.choose (k+1):ℝ) + ((b:ℝ)-n)*(n.choose k:ℝ) ≤ (b.choose (k+1):ℝ) := by
  rcases le_total n b with h|h
  · induction b, h using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [Nat.choose_succ_succ]
      push_cast
      have hc : (n.choose k:ℝ) ≤ (b.choose k:ℝ) := by exact_mod_cast Nat.choose_le_choose k hb
      linarith
  · induction n, h using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Nat.choose_succ_succ]
      push_cast
      have hc : (n.choose k:ℝ) ≤ ((n+1).choose k:ℝ) := by
        exact_mod_cast Nat.choose_le_choose k (Nat.le_succ n)
      have hn' : (b:ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith [mul_le_mul_of_nonpos_left hc (show (b:ℝ)-(n+1) ≤ 0 by linarith)]

theorem below_zero (hd : 0 < d) (ha : d ≤ a) (hn : (S.card:ℝ) ≤ a)
    (hb : (a:ℝ)-d ≤ S.card) (k : ℕ) :
    setsN G S k ≤ nodeN d a 0 k + ((S.card:ℝ)-a)/d * backN d a 0 k := by
  cases k with
  | zero => simp [sets_zero,node_const,backN,jump_const]
  | succ k =>
    refine (sets_triv G S (k+1)).trans ?_
    rw [node_zero,backN,Nat.zero_sub,jump_first ha]
    have h1 := choose_tangent (a-d) S.card k
    rw [Nat.cast_sub ha] at h1
    have h2 := choose_tangent a S.card k
    have hd' : (0:ℝ)<d := by exact_mod_cast hd
    field_simp
    linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hn),
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hb)]

def envelope (G : SimpleGraph V) (d a : ℕ) : Prop :=
  ∀ S : Finset V, admiss G d a S → ∀ j u : ℕ, j*d ≤ a → u ≤ d →
    S.card = a+j*d+u → ∀ k, setsN G S k ≤ stripN d a j u k

theorem bound_left (hd : 0 < d) (ha : d ≤ a) (ih : envelope G d a) (hs : admiss G d a S)
    (hj : j*d ≤ a) (k : ℕ) (w : ℝ) (hw : -(d:ℝ) ≤ w) (hw' : w ≤ 0)
    (he : (S.card:ℝ) = (a:ℝ)+j*d+w) :
    setsN G S k ≤ nodeN d a j k + w/d * backN d a j k := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at he
    have h := below_zero (G:=G) (S:=S) hd ha (by linarith) (by linarith) k
    rwa [show (S.card:ℝ)-a = w by linarith] at h
  | succ j =>
    rw [Nat.cast_add_one,add_mul,one_mul] at he
    have hj' : j*d ≤ a := by rw [add_mul,one_mul] at hj; omega
    have hlo : a+j*d ≤ S.card := by
      have h : (a:ℝ)+j*d ≤ S.card := by linarith
      exact_mod_cast h
    let u := S.card - (a+j*d)
    have hu : (u:ℝ) = (d:ℝ)+w := by
      rw [show u = S.card - (a+j*d) by rfl,Nat.cast_sub hlo,Nat.cast_add,Nat.cast_mul]
      linarith
    have hu' : u ≤ d := Nat.cast_le (α:=ℝ) |>.mp (by linarith)
    have h := ih S hs j u hj' hu' (by unfold u;omega) k
    refine h.trans_eq ?_
    rw [stripN,hu,aheadN,ite_eq_left hj,backN,Nat.add_sub_cancel,jumpN]
    have hd' : (0:ℝ)<d := by exact_mod_cast hd
    field_simp
    ring

theorem chord_bound (D u y c g p x : ℝ) (hd : 0 < D) (hu : 0 ≤ u) (hy : 0 ≤ y)
    (hu' : u ≤ D) (hy' : y ≤ D) (hp : g ≤ p)
    (h : x ≤ c+(u-y)/D*p ∨ x ≤ c+(u-y)/D*g) :
    x ≤ c+u/D*p - y/D*((c+u/D*p)-(c-g+u/D*g)) := by
  rcases h with h|h
  · refine h.trans ?_
    apply sub_nonneg.mp
    refine (mul_nonneg (mul_nonneg (div_nonneg hy hd.le) (div_nonneg (sub_nonneg.mpr hu') hd.le))
      (sub_nonneg.mpr hp)).trans_eq ?_
    field_simp
    ring
  · refine h.trans ?_
    apply sub_nonneg.mp
    refine (mul_nonneg (mul_nonneg (div_nonneg hu hd.le) (div_nonneg (sub_nonneg.mpr hy') hd.le))
      (sub_nonneg.mpr hp)).trans_eq ?_
    field_simp
    ring

theorem rem_chord (hd : 0 < d) (ha : d ≤ a) (ih : envelope G d a) (hs : admiss G d (a+1) S)
    (hj : j*d ≤ a) {u : ℕ} (hu : u ≤ d) (he : S.card = a+1+j*d+u) (k : ℕ) (hi : i ∈ S) :
    setsN G (remV G S i) k ≤ stripN d a j u k - degV G S i / d *
      (stripN d a j u k - (nodeN d a j k - backN d a j k + u/d*backN d a j k)) := by
  have hh : (S.card:ℝ) = (a:ℝ)+1+j*d+u := by exact_mod_cast he
  have hr : ((remV G S i).card:ℝ) = (a:ℝ)+j*d+((u:ℝ)-degV G S i) := by
    linarith [rem_card G hi]
  have hy : 0 ≤ degV G S i := Nat.cast_nonneg _
  have hy' : degV G S i ≤ d := Nat.cast_le.mpr (hs.1 i hi)
  have hu' : (u:ℝ) ≤ d := by exact_mod_cast hu
  apply chord_bound _ _ _ _ _ _ _ (by positivity) (by positivity) hy hu' hy' (slopes ha hj k).1
  by_cases ht : (nearV G S i).card ≤ u
  · left
    have hl : ((u - (nearV G S i).card:ℕ):ℝ) = (u:ℝ)-degV G S i := Nat.cast_sub ht
    have hx : (remV G S i).card = a+j*d+(u - (nearV G S i).card) := by
      rw [← hl] at hr
      exact_mod_cast hr
    have hb := ih _ (admiss_rem hs hi) j _ hj (by omega) hx k
    rwa [stripN,hl] at hb
  · right
    have ht' : (u:ℝ) ≤ degV G S i := Nat.cast_le.mpr (by omega)
    exact bound_left hd ha ih (admiss_rem hs hi) hj k _ (by linarith [Nat.cast_nonneg (α:=ℝ) u])
      (by linarith) hr

theorem sum_chord (hd : 0 < d) (hs : admiss G d (a+1) S) (h L R : ℝ)
    (he : (S.card:ℝ) = (a:ℝ)+1+h) (hl : R ≤ L) :
    (∑ i ∈ S, (L - degV G S i / d * (L-R))) ≤ ((a:ℝ)+1-h)*L + 2*h*R := by
  have h' := hs.2
  rw [he,Nat.cast_add_one,add_sub_cancel_left] at h'
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,← sum_div,← arcs,he]
  have hr : 2*h ≤ arcs G S S / d := (le_div_iff₀ hd').mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hl)]

theorem envelope_step (hd : 0 < d) (ha : d ≤ a) (ih : envelope G d a)
    (hs : admiss G d (a+1) S) (hj : j*d ≤ a) {u : ℕ} (hu : u ≤ d)
    (he : S.card = a+1+j*d+u) (k : ℕ) :
    setsN G S k ≤ stripN d (a+1) j u k := by
  cases k with
  | zero => rw [sets_zero,strip_const]
  | succ k =>
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+1 by positivity)
    rw [count_step]
    refine (sum_le_sum fun i hi => rem_chord hd ha ih hs hj hu he k hi).trans ?_
    refine le_trans ?_ (strip_step hd ha hj u (by positivity) (by exact_mod_cast hu) k)
    refine sum_chord hd hs _ _ _ ?_ ?_
    · rw [← add_assoc]
      exact_mod_cast he
    · rw [stripN]
      have hl := mul_le_mul_of_nonneg_left (slopes ha hj k).1 (show (0:ℝ) ≤ u/d by positivity)
      linarith [back_nn ha hj k]

theorem interior_suffices (hd : 0 < d) (ha : d ≤ a)
    (hyp : ∀ S : Finset V, admiss G d a S → ∀ j u : ℕ, j*d < a → u ≤ d →
      S.card = a+j*d+u → ∀ k, setsN G S k ≤ stripN d a j u k) :
    envelope G d a := by
  intro S hs j u hj hu he k
  rcases hj.eq_or_lt with hj|hj
  · have ht := admiss_card hd hs
    have hu0 : u=0 := by omega
    subst u
    simp only [stripN,Nat.cast_zero,zero_div,zero_mul,add_zero]
    cases j with
    | zero => simp at hj; omega
    | succ j =>
      rw [← strip_end hd (le_of_eq hj)]
      rw [add_mul,one_mul] at hj he
      exact hyp S hs j d (by omega) le_rfl (by omega) k
  · exact hyp S hs j u hj hu he k

theorem envelope_all (G : SimpleGraph V) (hd : 0 < d) (ha : d ≤ a) : envelope G d a := by
  induction a, ha using Nat.le_induction with
  | base =>
    apply interior_suffices hd le_rfl
    intro S hs j u hj hu he k
    have hj0 : j=0 := by
      by_contra hn
      exact (not_le.mpr hj) (by simpa using Nat.mul_le_mul_right d (show 1 ≤ j by omega))
    subst j
    exact strip_base hd hs (by simpa using he) k
  | succ a ha ih =>
    apply interior_suffices hd (Nat.le_succ_of_le ha)
    intro S hs j u hj hu he k
    exact envelope_step hd ha ih hs (Nat.le_of_lt_succ hj) hu he k

/- Transport to the exact counting convention of A3613. -/
noncomputable def boolSets (V : Type) [Fintype V] : (V → Bool) ≃ Finset V where
  toFun f := univ.filter fun i => f i = true
  invFun S i := decide (i ∈ S)
  left_inv := by intro f; funext i; simp
  right_inv := by intro S; ext i; simp

variable [Fintype V]

theorem bool_mem (g : V → Bool) (i : V) : i ∈ boolSets V g ↔ g i = true := by
  simp [boolSets]

theorem bool_stable (G : SimpleGraph V) (g : V → Bool) : Stable G g ↔ indV G (boolSets V g) := by
  simp only [Stable,Apart,indV,bool_mem]
  exact ⟨fun h i hi j hj he => h i j he hi hj,fun h i j he hi hj => h i hi j hj he⟩

theorem bool_card (g : V → Bool) : (boolSets V g).card = wtN g := by
  change (univ.filter fun i => g i = true).card = _
  rw [Finset.card_filter,wtN]
  exact sum_congr rfl fun i _ => by cases g i <;> simp

theorem univ_sets (G : SimpleGraph V) (k : ℕ) : setsN G univ k = (iSize G k:ℝ) := by
  have he (x : V → Bool) : boolSets V x ∈ layers G univ k ↔ Stable G x ∧ wtN x = k := by
    simp [layer_mem,bool_card,bool_stable,and_comm]
  unfold setsN iSize
  symm
  apply congrArg Nat.cast
  exact card_equiv (boolSets V) (fun x => by simp [he])

noncomputable def indSeries (G : SimpleGraph V) : ℝ[X] :=
  ∑ x : V → Bool, if Stable G x then X ^ wtN x else 0

theorem series_coeff (G : SimpleGraph V) (k : ℕ) :
    (indSeries G).coeff k = (iSize G k:ℝ) := by
  rw [indSeries,finsetSum_coeff,iSize,Finset.card_filter,Nat.cast_sum]
  refine sum_congr rfl ?_
  intro x _
  by_cases h : Stable G x <;> simp [h,coeff_X_pow,eq_comm]

theorem series_eval (G : SimpleGraph V) (z : ℝ) : eval z (indSeries G) = poly G z := by
  rw [indSeries,eval_finsetSum,poly]
  refine sum_congr rfl ?_
  intro x _
  by_cases h : Stable G x <;> simp [h]

theorem blocks_equal (m d k : ℕ) :
    nodeN d (m*d) m k = (iSize (copies m (completeB d)) k:ℝ) := by
  have he : indSeries (copies m (completeB d)) = blockP d ^ m := by
    apply Polynomial.funext
    intro z
    rw [series_eval,prove_claim_14,complete_poly]
    simp [blockP]
  rw [← series_coeff,he,nodeN,modelP,Nat.sub_self,pow_zero,one_mul]

theorem full_bound (G : SimpleGraph V) (hd : 0 < d) (hr : Reg G d)
    (m : ℕ) (hm : Fintype.card V = 2*(m*d)) (k : ℕ) :
    iSize G k ≤ iSize (copies m (completeB d)) k := by
  by_cases hm0 : m = 0
  · subst m
    have he : Fintype.card V = 0 := by simpa using hm
    have hc : (univ : Finset V).card = 0 := by rwa [card_univ]
    have hw := sets_triv G univ k
    rw [univ_sets,hc] at hw
    rw [← Nat.cast_le (α:=ℝ),← blocks_equal]
    simpa [node_zero] using hw
  have hg (i : V) : (nearV G univ i).card = d := by
    rw [nearV,card_filter]
    exact hr i
  have ha : d ≤ m*d := by simpa using Nat.mul_le_mul_right d (show 1 ≤ m by omega)
  have hs : admiss G d (m*d) univ := by
    refine ⟨fun i _ => (hg i).le,?_⟩
    simp only [arcs,degV,hg,sum_const,nsmul_eq_mul,card_univ,hm]
    push_cast
    exact le_of_eq (by ring)
  have h := envelope_all G hd ha univ hs m 0 le_rfl (Nat.zero_le d)
    (by rw [card_univ,hm,two_mul,add_zero]) k
  rw [univ_sets,stripN,Nat.cast_zero,zero_div,zero_mul,add_zero,blocks_equal] at h
  exact_mod_cast h

theorem prove_claim_28 : Audit.A3613.claim_28 := by
  intro V fv G hc d hd hr k
  apply full_bound _ hd (reg_copies d hr)
  rw [Fintype.card_prod,Fintype.card_fin,← mul_assoc,bip_even hd hr hc,mul_comm]

end Sub.S3709
