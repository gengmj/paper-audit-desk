import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3749

def auditAdd {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) : Finset G :=
  (A.product B).image (fun p => p.1 + p.2)

def auditSub {G : Type*} [Sub G] [DecidableEq G] (A B : Finset G) : Finset G :=
  (A.product B).image (fun p => p.1 - p.2)

def auditMul {G : Type*} [Mul G] [DecidableEq G] (A B : Finset G) : Finset G :=
  (A.product B).image (fun p => p.1 * p.2)

def auditDilate {F : Type*} [Mul F] [DecidableEq F] (A : Finset F) (x : F) : Finset F :=
  A.image (fun a => x * a)

def auditLinearSurjection {F : Type*} [Field F] (B : Finset F) (k : ℕ) : Prop :=
  ∃ ξ : Fin k → F, ∀ y : F,
    ∃ a : Fin k → {x : F // x ∈ B}, (∑ i, (a i).val * ξ i) = y

def auditEnlarge {F : Type*} [Field F] [DecidableEq F] (B : Finset F) : Finset F :=
  auditAdd (auditMul B (auditSub B B)) (auditMul B (auditSub B B))

open scoped Pointwise

noncomputable def auditPolynomialImage {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (A : Finset F) : Finset F :=
  Finset.univ.image (fun a : Fin m → {x : F // x ∈ A} =>
    MvPolynomial.eval₂ (Int.castRingHom F) (fun i => (a i).val) P)

def auditCovered {F : Type*} [Field F] [DecidableEq F]
    (K C : ℝ) (S T : Finset F) : Prop :=
  ∃ X : Finset F, (X.card : ℝ) ≤ C * K ^ C ∧ S ⊆ auditAdd X T

noncomputable def auditRelationCount {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) : ℕ := by
  classical
  exact ∑ b ∈ B, (A.filter (fun a => R a b)).card

noncomputable def auditTripleCount {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) : ℕ := by
  classical
  exact ∑ b ∈ B, ((A.filter (fun a => R a b)).offDiag).card

noncomputable def auditSixCount {G : Type*} [AddGroup G]
    (A B : Finset G) (z : G) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin 3 → {a : G // a ∈ A})).product
    (Finset.univ : Finset (Fin 3 → {b : G // b ∈ B}))).filter
      (fun p => z = ((p.1 0).val - (p.2 0).val) -
        ((p.1 1).val - (p.2 1).val) + ((p.1 2).val - (p.2 2).val))).card

noncomputable def auditIncidences {F : Type*} [Field F] {n : ℕ}
    (P : Finset (Fin n → F)) (L : Finset (AffineSubspace F (Fin n → F))) : ℕ := by
  classical
  exact ((P.product L).filter (fun p => p.1 ∈ p.2)).card

noncomputable def auditProjectiveIncidences {F : Type*} [Field F]
    (P L : Finset (Submodule F (Fin 3 → F))) : ℕ := by
  classical
  exact ((P.product L).filter (fun p => p.1 ≤ p.2)).card

def auditDistances {F : Type*} [Field F] [DecidableEq F]
    (P : Finset (Fin 2 → F)) : Finset F :=
  (P.product P).image (fun p => (p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2)

noncomputable def auditLinesInPlane {F : Type*} [Field F]
    (L : Finset (AffineSubspace F (Fin 3 → F)))
    (π : AffineSubspace F (Fin 3 → F)) : ℕ := by
  classical
  exact (L.filter (fun l => l ≤ π)).card

def claim_1 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [Fact q.Prime] (A : Finset (ZMod q)),
        (q : ℝ) ^ δ < (A.card : ℝ) →
        (A.card : ℝ) < (q : ℝ) ^ (1 - δ) →
        c * (A.card : ℝ) ^ (1 + ε) ≤
          max ((auditAdd A A).card : ℝ) ((auditMul A A).card : ℝ)

def claim_2 : Prop :=
  ∀ C : ℝ, 0 < C →
    ∃ D : ℝ, 0 < D ∧
      ∀ (q : ℕ) [Fact q.Prime] (K : ℝ), 1 ≤ K →
        ∀ A B : Finset (ZMod q), A.Nonempty →
          ((auditAdd A B).card : ℝ) ≤ C * K ^ C * (A.card : ℝ) ∨
          ((auditSub A B).card : ℝ) ≤ C * K ^ C * (A.card : ℝ) →
          ∃ X : Finset (ZMod q),
            (X.card : ℝ) ≤ D * K ^ D ∧ B ⊆ auditAdd X (auditSub A A)

def claim_3 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (B : Finset (ZMod q)), B.Nonempty →
    ∀ n : ℕ, 0 < n →
      auditLinearSurjection B (n + 1) → auditLinearSurjection (auditEnlarge B) n

def claim_4 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (A B : Finset F),
    A.Nonempty → B.Nonempty →
      ∃ ξ : F, ξ ≠ 0 ∧
        min ((A.card : ℝ) * (B.card : ℝ) / 2) ((Fintype.card F : ℝ) / 10) ≤
          ((auditAdd A (auditDilate B ξ)).card : ℝ)

def claim_5 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Type) [AddCommGroup G] [DecidableEq G]
        (A B : Finset G) (K : ℝ),
        A.Nonempty → B.Nonempty →
        ((A + B).card : ℝ) ≤ K * min (A.card : ℝ) (B.card : ℝ) →
          ∀ i j : ℕ, i + j = n →
            ((i • A - j • A).card : ℝ) ≤ C * K ^ C * (A.card : ℝ)

def claim_6 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (H : Type) [AddCommGroup H] [DecidableEq H]
      (A B : Finset H) (G : Finset (H × H)) (K : ℝ),
      0 < K → A.card = B.card → G ⊆ A.product B →
      (A.card : ℝ) * (B.card : ℝ) / K ≤ (G.card : ℝ) →
      ((G.image (fun p => p.1 + p.2)).card : ℝ) ≤ K * (A.card : ℝ) →
        (∃ A' B' : Finset H, A' ⊆ A ∧ B' ⊆ B ∧
          c * K ^ (-C) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
          c * K ^ (-C) * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
          ((auditSub A' B').card : ℝ) ≤ C * K ^ C * (A.card : ℝ)) ∧
        (∀ a ∈ A, ∀ b ∈ B,
          c * K ^ (-C) * (A.card : ℝ) ^ 5 ≤ (auditSixCount A B (a - b) : ℝ))

def claim_7 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (q : ℕ) [Fact q.Prime] (A : Finset (ZMod q)) (K : ℝ),
      A.Nonempty →
      ((auditAdd A A).card : ℝ) ≤ K * (A.card : ℝ) →
      ((auditMul A A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ A' : Finset (ZMod q), A' ⊆ A ∧
          c * K ^ (-C) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
          ((auditSub (auditMul A' A') (auditMul A' A')).card : ℝ) ≤
            C * K ^ C * (A'.card : ℝ)

def claim_8 : Prop :=
  ∀ (m : ℕ) (P : MvPolynomial (Fin m) ℤ),
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (A : Finset F) (K : ℝ),
        A.Nonempty → 1 ∈ A → 1 ≤ K →
        ((auditSub (auditMul A A) (auditMul A A)).card : ℝ) ≤ K * (A.card : ℝ) →
          ((auditPolynomialImage P A).card : ℝ) ≤ C * K ^ C * (A.card : ℝ)

def claim_9 : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ →
      ∃ C₃ : ℝ, 0 < C₃ ∧
        ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
          (A : Finset F) (K : ℝ),
          1 ∈ A → 1 ≤ K →
          ((auditSub (auditMul A A) (auditMul A A)).card : ℝ) ≤ K * (A.card : ℝ) →
            (∀ x ∈ A, auditCovered K C₀ (auditDilate A x) (auditSub A A)) ∧
            (∀ x y : F,
              auditCovered K C₁ (auditDilate A x) (auditSub A A) →
              auditCovered K C₂ (auditDilate A y) (auditSub A A) →
                auditCovered K C₃ (auditDilate A (x + y)) (auditSub A A) ∧
                auditCovered K C₃ (auditDilate A (x - y)) (auditSub A A) ∧
                auditCovered K C₃ (auditDilate A (x * y)) (auditSub A A))

def claim_10 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (δ : ℝ) (q : ℕ) [Fact q.Prime] (A : Finset (ZMod q)),
      0 < δ → (q : ℝ) ^ δ < (A.card : ℝ) →
      (A.card : ℝ) < (q : ℝ) ^ (1 - δ) →
        ∃ k : ℕ, 0 < k ∧ c / δ ≤ (k : ℝ) ∧ (k : ℝ) ≤ C / δ ∧
          ∃ ξ : Fin k → ZMod q, (∀ i, ξ i ≠ 0) ∧
            ∀ y : ZMod q, ∃ a : Fin k → {x : ZMod q // x ∈ A},
              (∑ i, (a i).val * ξ i) = y

def claim_11 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ C K₀ : ℝ, 0 < C ∧ 1 < K₀ ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (A : Finset F) (K : ℝ),
        K₀ ≤ K → (Fintype.card F : ℝ) ^ δ < (A.card : ℝ) →
        ((auditAdd A A).card : ℝ) ≤ K * (A.card : ℝ) →
        ((auditMul A A).card : ℝ) ≤ K * (A.card : ℝ) →
          ∃ (G : Subfield F) (ξ : F) (X : Finset F),
            (Nat.card G : ℝ) ≤ K ^ C * (A.card : ℝ) ∧ ξ ≠ 0 ∧
            (X.card : ℝ) ≤ K ^ C ∧
            ∀ a ∈ A, (∃ g : F, g ∈ G ∧ ξ * g = a) ∨ a ∈ X

def claim_12 : Prop :=
  ∀ c₀ : ℝ, 0 < c₀ →
    ∃ C₀ c₁ : ℝ, 0 < C₀ ∧ 0 < c₁ ∧
      ∀ (α β : Type) (A : Finset α) (B : Finset β)
        (R : α → β → Prop) (X : ℝ),
        0 ≤ X → C₀ * (B.card : ℝ) ≤ X →
        c₀ * X ≤ (auditRelationCount A B R : ℝ) →
          c₁ * X ^ 2 / (B.card : ℝ) ≤ (auditTripleCount A B R : ℝ)

def claim_13 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (F : Type) [Field F] [Fintype F]
      (P : Finset (Fin 2 → F)) (L : Finset (AffineSubspace F (Fin 2 → F))),
      (∀ l ∈ L, Module.finrank F l.direction = 1) →
        (auditIncidences P L : ℝ) ≤
          C * (Real.sqrt (P.card : ℝ) * (L.card : ℝ) + (P.card : ℝ))

def claim_14 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (A : Finset F),
    ∃ (P : Finset (Fin 2 → F)) (L : Finset (AffineSubspace F (Fin 2 → F))),
      (∀ l ∈ L, Module.finrank F l.direction = 1) ∧
      P.card = (auditAdd A A).card * (auditMul A A).card ∧
      L.card = A.card ^ 2 ∧ A.card ^ 3 ≤ auditIncidences P L

def claim_15 : Prop :=
  ∀ α : ℝ, 0 < α → α < 2 →
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (q : ℕ) [Fact q.Prime] (P L : Finset (Submodule (ZMod q) (Fin 3 → ZMod q))),
        (∀ p ∈ P, Module.finrank (ZMod q) p = 1) →
        (∀ l ∈ L, Module.finrank (ZMod q) l = 2) →
        (P.card : ℝ) ≤ (q : ℝ) ^ α → (L.card : ℝ) ≤ (q : ℝ) ^ α →
          (auditProjectiveIncidences P L : ℝ) ≤
            C * ((q : ℝ) ^ α) ^ ((3 : ℝ) / 2 - ε)

def claim_16 : Prop :=
  ∀ α : ℝ, 0 < α → α < 2 →
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime] (P : Finset (Fin 2 → ZMod p)),
        p % 4 = 3 → (P.card : ℝ) = (p : ℝ) ^ α →
          c * (P.card : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ ((auditDistances P).card : ℝ)

def claim_17 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ c₀ C₀ W : ℝ, 0 < c₀ → 0 < C₀ → 0 < W →
      ∃ c : ℝ, 0 < c ∧
        ∀ (q : ℕ) [Fact q.Prime]
          (P : Finset (Fin 3 → ZMod q))
          (L : Finset (AffineSubspace (ZMod q) (Fin 3 → ZMod q))),
          (∀ l ∈ L, Module.finrank (ZMod q) l.direction = 1) →
          c₀ * (q : ℝ) ^ (2 : ℕ) ≤ (L.card : ℝ) →
          (L.card : ℝ) ≤ C₀ * (q : ℝ) ^ (2 : ℕ) →
          (∀ π : AffineSubspace (ZMod q) (Fin 3 → ZMod q),
            Module.finrank (ZMod q) π.direction = 2 →
              (auditLinesInPlane L π : ℝ) ≤ W * (q : ℝ)) →
          (∀ l ∈ L, ∀ x ∈ l, x ∈ P) →
            c * (q : ℝ) ^ ((5 : ℝ) / 2 + ε) ≤ (P.card : ℝ)

abbrev SpacePoint (q : ℕ) := Fin 3 → ZMod q
abbrev SpaceFlat (q : ℕ) [Fact q.Prime] := AffineSubspace (ZMod q) (SpacePoint q)

noncomputable def richPoints {q : ℕ} [Fact q.Prime] (P : Finset (SpacePoint q))
    (L : Finset (SpaceFlat q)) (threshold : ℝ) : Finset (SpacePoint q) := by
  classical
  exact P.filter (fun x => threshold ≤ ((L.filter (fun l => x ∈ l)).card : ℝ))

noncomputable def richLines {q : ℕ} [Fact q.Prime] (P : Finset (SpacePoint q))
    (L : Finset (SpaceFlat q)) (threshold : ℝ) : Finset (SpaceFlat q) := by
  classical
  exact L.filter (fun l => threshold ≤ ((P.filter (fun x => x ∈ l)).card : ℝ))

def meetsAffine {q : ℕ} [Fact q.Prime] (a b : SpaceFlat q) : Prop :=
  ∃ x : SpacePoint q, x ∈ a ∧ x ∈ b

def kakeyaSetup {q : ℕ} [Fact q.Prime] (P : Finset (SpacePoint q))
    (L : Finset (SpaceFlat q)) (M ε : ℝ) : Prop :=
  (∀ l ∈ L, Module.finrank (ZMod q) l.direction = 1) ∧
  (q : ℝ)^2 / M ≤ L.card ∧ (L.card : ℝ) ≤ M * (q : ℝ)^2 ∧
  (∀ π : SpaceFlat q, Module.finrank (ZMod q) π.direction = 2 →
    (auditLinesInPlane L π : ℝ) ≤ M * q) ∧
  (∀ l ∈ L, ∀ x ∈ l, x ∈ P) ∧
  (P.card : ℝ) ≤ M * (q : ℝ)^((5 : ℝ)/2 + ε)

noncomputable def commonStems {q : ℕ} [Fact q.Prime] (P₂ : Finset (SpacePoint q))
    (L₂ : Finset (SpaceFlat q)) (a b : SpaceFlat q) : Finset (SpaceFlat q) := by
  classical
  exact L₂.filter (fun l => l ≠ a ∧ l ≠ b ∧
    (∃ x ∈ P₂, x ∈ l ∧ x ∈ a) ∧ (∃ x ∈ P₂, x ∈ l ∧ x ∈ b))

noncomputable def hairbrush {q : ℕ} [Fact q.Prime] (L₁ : Finset (SpaceFlat q))
    (a b stem : SpaceFlat q) : Finset (SpaceFlat q) := by
  classical
  exact L₁.filter (fun l => l ≠ stem ∧ ∃ x : SpacePoint q,
    x ∈ l ∧ x ∈ stem ∧ x ∉ a ∧ x ∉ b)

noncomputable def trimmedBrush {q : ℕ} [Fact q.Prime] (L₁ : Finset (SpaceFlat q))
    (a b stem : SpaceFlat q) : Finset (SpaceFlat q) := by
  classical
  exact (hairbrush L₁ a b stem).filter (fun l => ¬ meetsAffine l a ∧ ¬ meetsAffine l b)

noncomputable def trimmedStems {q : ℕ} [Fact q.Prime] (stems : Finset (SpaceFlat q))
    (a b stem : SpaceFlat q) : Finset (SpaceFlat q) := by
  classical
  exact (stems.erase stem).filter (fun l => ¬ ∃ x : SpacePoint q,
    x ∈ l ∧ x ∈ stem ∧ (x ∈ a ∨ x ∈ b))

noncomputable def popularBrush {q : ℕ} [Fact q.Prime]
    (L₁ stems : Finset (SpaceFlat q)) (a b stem : SpaceFlat q)
    (threshold : ℝ) : Finset (SpaceFlat q) := by
  classical
  exact (trimmedBrush L₁ a b stem).filter (fun l => threshold ≤
    (((trimmedStems stems a b stem).filter (fun s => l ∈ trimmedBrush L₁ a b s)).card : ℝ))

def claim_18 : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∀ (q : ℕ) [Fact q.Prime] (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ (P : Finset (SpacePoint q)) (L : Finset (SpaceFlat q)),
        kakeyaSetup P L M ε →
        let P₁ := richPoints P L ((q : ℝ)^((1 : ℝ)/2 - ε) / M)
        let L₁ := richLines P₁ L ((q : ℝ)/M)
        ∀ a b d : SpaceFlat q,
          Module.finrank (ZMod q) a.direction = 1 →
          Module.finrank (ZMod q) b.direction = 1 →
          Module.finrank (ZMod q) d.direction = 1 →
          ¬ meetsAffine a b → ¬ meetsAffine a d → ¬ meetsAffine b d →
          (Set.ncard {l ∈ (L₁ : Set (SpaceFlat q)) |
            meetsAffine a l ∧ meetsAffine b l ∧ meetsAffine d l} : ℝ) ≤
              C * (q : ℝ)^((1 : ℝ)/2 + C*ε)

def claim_19 : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∀ (q : ℕ) [Fact q.Prime] (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ (P : Finset (SpacePoint q)) (L : Finset (SpaceFlat q)),
        kakeyaSetup P L M ε →
        let t := (q : ℝ)^((1 : ℝ)/2 - ε) / M
        let P₁ := richPoints P L t
        let L₁ := richLines P₁ L ((q : ℝ)/M)
        let P₂ := richPoints P₁ L₁ t
        let L₂ := richLines P₂ L₁ ((q : ℝ)/M)
        ∀ a ∈ L₁, ∀ b ∈ L₁, a ≠ b → ¬ meetsAffine a b →
          ∀ stem ∈ commonStems P₂ L₂ a b,
            ((hairbrush L₁ a b stem).card : ℝ) ≤ C * (q : ℝ)^((3 : ℝ)/2 + C*ε)

def claim_20 : Prop := by
  classical
  exact ∀ M : ℝ, 1 ≤ M → ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∀ (q : ℕ) [Fact q.Prime] (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ (P : Finset (SpacePoint q)) (L : Finset (SpaceFlat q)),
        kakeyaSetup P L M ε →
        let t := (q : ℝ)^((1 : ℝ)/2 - ε) / M
        let P₁ := richPoints P L t
        let L₁ := richLines P₁ L ((q : ℝ)/M)
        let P₂ := richPoints P₁ L₁ t
        let L₂ := richLines P₂ L₁ ((q : ℝ)/M)
        ∀ a ∈ L₁, ∀ b ∈ L₁, a ≠ b → ¬ meetsAffine a b →
          a.direction ≠ b.direction →
          let stems := commonStems P₂ L₂ a b
          ∀ stem ∈ stems,
            let S := trimmedStems stems a b stem
            let H := popularBrush L₁ stems a b stem
              ((q : ℝ)^(-(1 : ℝ)/2 - M*ε) * (stems.card : ℝ) / M)
            ∃ (pointMap : {l // l ∈ S} → (Fin 2 → ZMod q))
              (lineMap : {l // l ∈ H} → AffineSubspace (ZMod q) (Fin 2 → ZMod q)),
              Function.Injective pointMap ∧
              (∀ l, Module.finrank (ZMod q) (lineMap l).direction = 1) ∧
              (∀ line, ((Finset.univ.filter (fun l => lineMap l = line)).card : ℝ) ≤
                (q : ℝ)^((1 : ℝ)/2 + C*ε)) ∧
              ∀ s l, l.val ∈ trimmedBrush L₁ a b s.val → pointMap s ∈ lineMap l

end Audit.A3749
