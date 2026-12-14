import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3729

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
        ∀ A B : Finset (ZMod q),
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

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  obtain ⟨D, _, hD⟩ := h 1 (by norm_num)
  have hsmall :
      ((auditAdd (∅ : Finset (ZMod 2)) {0}).card : ℝ) ≤
        (1 : ℝ) * (1 : ℝ) ^ (1 : ℝ) * ((∅ : Finset (ZMod 2)).card : ℝ) := by
    simp [auditAdd]
  obtain ⟨X, _, hcover⟩ :=
    hD 2 1 (by norm_num) ∅ {0} (Or.inl hsmall)
  have hz := hcover (Finset.mem_singleton_self (0 : ZMod 2))
  simp [auditAdd, auditSub] at hz

theorem prove_claim_5 : claim_5 := by
  intro n hn
  refine ⟨((n + 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro G _ _ A B K hA hB hsum i j hij
  have hbpos : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hmin : 0 < min (A.card : ℝ) (B.card : ℝ) :=
    lt_min (by exact_mod_cast hA.card_pos) hbpos
  have hK : 0 ≤ K := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.cast_nonneg _).trans hsum)) (mul_neg_of_neg_of_pos h hmin)
  have hden := hsum.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hK)
  have hnum := hsum.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hK)
  have hBsize : (B.card : ℝ) ≤ K * A.card :=
    (by exact_mod_cast (Finset.card_le_card_add_left (t := B) hA) :
      (B.card : ℝ) ≤ (A + B).card).trans hnum
  have hratio : ((B + A).card : ℝ) / B.card ≤ K := by
    rw [div_le_iff₀ hbpos, add_comm B A]
    exact hden
  have hraw := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hB A i j
  have hreal : ((i • A - j • A).card : ℝ) ≤
      (((B + A).card : ℝ) / B.card) ^ (i + j) * B.card := by
    have lifted : (((((i • A - j • A).card : ℚ≥0) : ℝ))) ≤
        (((((B + A).card : ℚ≥0) / B.card) ^ (i + j) * B.card : ℚ≥0) : ℝ) := by
      exact_mod_cast hraw
    simpa using lifted
  rw [hij] at hreal
  calc
    _ ≤ _ := hreal
    _ ≤ K ^ n * (K * (A.card : ℝ)) := by gcongr
    _ = K ^ (n+1) * (A.card : ℝ) := by rw [pow_succ]; ring
    _ ≤ _ := by
      rw [Real.rpow_natCast]
      have hc : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg (pow_nonneg hK (n+1)) (Nat.cast_nonneg A.card))]

theorem prove_claim_12 : claim_12 := by
  classical
  intro c hc
  refine ⟨2 / c, c ^ 2 / 2, by positivity, by positivity, ?_⟩
  intro α β A B R X hX hlarge hrel
  by_cases he : B = ∅
  · simp [he, auditTripleCount]
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  let d := fun b => (A.filter (fun a => R a b)).card
  let E : ℝ := ∑ b ∈ B, (d b : ℝ)
  let T : ℝ := (auditTripleCount A B R : ℝ)
  have hE : c * X ≤ E := by simpa [E, d, auditRelationCount] using hrel
  have htwo : 2 * (B.card : ℝ) ≤ c * X := by
    calc
      _ = c * (2 / c * (B.card : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlarge hc.le
  have hdecomp : ∑ b ∈ B, (d b : ℝ)^2 = T + E := by
    simp only [T, E, auditTripleCount, Nat.cast_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.offDiag_card]
    change (d b : ℝ)^2 = ((d b * d b - d b : ℕ) : ℝ) + d b
    have hl : d b ≤ d b * d b := by nlinarith [Nat.le_mul_self (d b)]
    rw [Nat.cast_sub hl, Nat.cast_mul]
    ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := B) (f := fun b => (d b : ℝ))
  rw [hdecomp] at hcs
  change E^2 ≤ (B.card : ℝ) * (T + E) at hcs
  change _ ≤ T
  apply (div_le_iff₀ hb).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr (htwo.trans hE)) (show 0 ≤ E by linarith [mul_nonneg hc.le hX]),
    sq_le_sq' (show -(E) ≤ c*X by linarith [mul_nonneg hc.le hX]) hE]

theorem prove_claim_3 : claim_3 := by
  classical
  intro q inst B _ n hn hs
  letI : Fact q.Prime := inst
  obtain ⟨ξ, hξ⟩ := hs
  let f : (Fin (n + 1) → {x : ZMod q // x ∈ B}) → ZMod q :=
    fun a => ∑ i, (a i).val * ξ i
  have hsurj : Function.Surjective f := hξ
  have hnotinj : ¬ Function.Injective f := by
    intro hi
    have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hi, hsurj⟩)
    have heq : B.card ^ (n + 1) = q := by
      simpa using hcard
    have hprime : (B.card ^ (n + 1)).Prime := by
      rw [heq]
      exact Fact.out
    exact Nat.Prime.not_prime_pow (by omega) hprime
  obtain ⟨a, b, heq, hab⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    by_contra! h
    exact hnotinj (fun _ _ he => h _ _ he)
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by
    by_contra! h
    exact hab (funext h)
  let d : ZMod q := (a j).val - (b j).val
  have hd : d ≠ 0 := by
    intro h
    apply hj
    exact Subtype.ext (sub_eq_zero.mp h)
  have hrel : ∑ i, ((a i).val - (b i).val) * ξ i = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr heq
  rw [Fin.sum_univ_succAbove (fun i => ((a i).val - (b i).val) * ξ i) j] at hrel
  refine ⟨fun i : Fin n => ξ (j.succAbove i), ?_⟩
  intro y
  obtain ⟨c, hc⟩ := hξ (d⁻¹ * y)
  let z : Fin n → ZMod q := fun i =>
    (c (j.succAbove i)).val * d -
      (c j).val * ((a (j.succAbove i)).val - (b (j.succAbove i)).val)
  have hz : ∀ i, z i ∈ auditEnlarge B := by
    intro i
    apply Finset.mem_image.mpr
    refine ⟨((c (j.succAbove i)).val * d,
      (c j).val * ((b (j.succAbove i)).val - (a (j.succAbove i)).val)), ?_, ?_⟩
    · apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_image.mpr
        refine ⟨((c (j.succAbove i)).val, d), ?_, rfl⟩
        apply Finset.mem_product.mpr
        refine ⟨(c (j.succAbove i)).property, ?_⟩
        exact Finset.mem_image.mpr ⟨((a j).val, (b j).val),
          Finset.mem_product.mpr ⟨(a j).property, (b j).property⟩, rfl⟩
      · apply Finset.mem_image.mpr
        refine ⟨((c j).val,
          (b (j.succAbove i)).val - (a (j.succAbove i)).val), ?_, rfl⟩
        apply Finset.mem_product.mpr
        refine ⟨(c j).property, ?_⟩
        exact Finset.mem_image.mpr
          ⟨((b (j.succAbove i)).val, (a (j.succAbove i)).val),
            Finset.mem_product.mpr
              ⟨(b (j.succAbove i)).property, (a (j.succAbove i)).property⟩, rfl⟩
    · dsimp [z]
      ring
  refine ⟨fun i => ⟨z i, hz i⟩, ?_⟩
  have hpart₁ :
      (∑ i : Fin n, ((c (j.succAbove i)).val * d) * ξ (j.succAbove i)) =
        d * ∑ i : Fin n, (c (j.succAbove i)).val * ξ (j.succAbove i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hpart₂ :
      (∑ i : Fin n,
        ((c j).val * ((a (j.succAbove i)).val - (b (j.succAbove i)).val)) *
          ξ (j.succAbove i)) =
        (c j).val * ∑ i : Fin n,
          ((a (j.succAbove i)).val - (b (j.succAbove i)).val) * ξ (j.succAbove i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (∑ i : Fin n, z i * ξ (j.succAbove i)) = y
  dsimp [z]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, hpart₁, hpart₂]
  have hy : d * (d⁻¹ * y) = y := by
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  rw [Fin.sum_univ_succAbove (fun i => (c i).val * ξ i) j] at hc
  change d * ξ j + _ = 0 at hrel
  calc
    _ = d * ((c j).val * ξ j +
          ∑ i : Fin n, (c (j.succAbove i)).val * ξ (j.succAbove i)) := by
      linear_combination - (c j).val * hrel
    _ = y := by rw [hc, hy]

end Audit.A3729
