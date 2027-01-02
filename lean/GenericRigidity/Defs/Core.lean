-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for Generic Rigidity

Shared mathematical definitions used across all four parts of the paper:
- Part I: Distances between boundary points (simple metrics, Michel's conjecture)
- Part II: Lens data (strictly convex boundary, regular comparison metrics)
- Part III: Marked length spectrum (closed Anosov manifolds)
- Part IV: Unitary connections (holonomy traces and connection Laplacian spectrum)

Every definition in this file uses real Mathlib types (`Submodule`, `EuclideanSpace`,
`MetricSpace`, `LipschitzWith`, `IsOpen`, `Dense`, `MeasureTheory.volume`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Set Filter

namespace GenericRigidity

/-! ### 1. Residual sets and genericity -/

/-- A subset `S` of a topological space `X` is **residual** (generic) if it contains
a countable intersection of open dense sets (Paper Section 1, p. 2). -/
def IsResidual {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ Dense (U n)) ∧ (⋂ n, U n) ⊆ S

/-! ### 2. Finite and infinite codimension of subspaces -/

/-- A real subspace `T ⊆ E` has **finite codimension** if the quotient `E ⧸ T`
is finite-dimensional over `ℝ`. -/
def HasFiniteCodim {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Submodule ℝ E) : Prop :=
  Module.Finite ℝ (E ⧸ T)

/-- A real subspace `T ⊆ E` has **codimension at most `m`** if `E ⧸ T` is
finite-dimensional with `finrank ≤ m`. -/
def HasCodimLe {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Submodule ℝ E) (m : ℕ) : Prop :=
  Module.Finite ℝ (E ⧸ T) ∧ Module.finrank ℝ (E ⧸ T) ≤ m

/-- A real subspace `T ⊆ E` has **infinite codimension** if `E ⧸ T` is not
finite-dimensional over `ℝ`. -/
def HasInfiniteCodim {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Submodule ℝ E) : Prop :=
  ¬ HasFiniteCodim T

/-! ### 3. Compact parameter spaces of finite dimension `k` -/

/-- A compact metric space `Q` of covering dimension `k` represented by a finite
atlas of Lipschitz chart inverses from bounded subsets of `ℝ^k`. Every compact smooth
`k`-manifold (possibly with boundary) satisfies this, including a point (`k = 0`)
and closed cubes `[0, 1]^k`. -/
structure CompactParamManifold (Q : Type*) [PseudoMetricSpace Q] (k : ℕ) where
  compact : CompactSpace Q
  numCharts : ℕ
  chartDom : Fin numCharts → Set (EuclideanSpace ℝ (Fin k))
  chartMap : Fin numCharts → EuclideanSpace ℝ (Fin k) → Q
  chartLip : ∀ i, ∃ K : NNReal, LipschitzOnWith K (chartMap i) (chartDom i)
  chartCover : ∀ q : Q, ∃ i : Fin numCharts, ∃ x ∈ chartDom i, chartMap i x = q

/-! ### 4. Splittings `D = Y ⊕ Z` with finite-dimensional `Y` and `C^l` seminorms -/

/-- A direct-sum splitting `D = Y ⊕ Z` of a real vector space `D` with `dim Y = m`,
equipped with an explicit isomorphism `embY : ℝ^m ≃ₗ Y` and coordinate projections
`prY : D →ₗ ℝ^m`, `prZ : D →ₗ D`, together with a `C^l`-type seminorm `snorm` on `D`. -/
structure FinDimSplitting (D : Type*) [AddCommGroup D] [Module ℝ D] (m : ℕ) where
  embY : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] D
  prY : D →ₗ[ℝ] EuclideanSpace ℝ (Fin m)
  prZ : D →ₗ[ℝ] D
  prY_embY : ∀ y, prY (embY y) = y
  prZ_embY : ∀ y, prZ (embY y) = 0
  prY_prZ : ∀ d, prY (prZ d) = 0
  decomp : ∀ d, embY (prY d) + prZ d = d
  snorm : D → ℝ
  snorm_nonneg : ∀ d, 0 ≤ snorm d
  snorm_zero : snorm 0 = 0
  snorm_neg : ∀ d, snorm (-d) = snorm d
  snorm_add_le : ∀ d₁ d₂, snorm (d₁ + d₂) ≤ snorm d₁ + snorm d₂
  snorm_smul : ∀ (a : ℝ) (d : D), snorm (a • d) = |a| * snorm d

/-- The Lipschitz-graph inequality with `r` additional bounded parameters (`ci:lip`,
`cv:lip`, `cl:lip`, `co:lip`) on a subset `A ⊆ C` of an affine space modeled on `D`.
Here `diff : C → C → D` is the affine difference `g₁ - g₂`. -/
structure LipGraphData {C D : Type*} [TopologicalSpace C] [AddCommGroup D] [Module ℝ D]
    (diff : C → C → D) (N : ℕ) (A : Set C) where
  isClosed : IsClosed A
  r : ℕ
  split : FinDimSplitting D (N + r)
  θ : C → EuclideanSpace ℝ (Fin r)
  θ_bound : ∃ M : ℝ, ∀ g ∈ A, ‖θ g‖ ≤ M
  C_lip : ℝ
  C_lip_nonneg : 0 ≤ C_lip
  lip_ineq : ∀ g₁ ∈ A, ∀ g₂ ∈ A,
    ‖split.prY (diff g₁ g₂)‖ ≤
      C_lip * (split.snorm (split.prZ (diff g₁ g₂)) + ‖θ g₁ - θ g₂‖)

/-- A countable covering of a set `E ⊆ C` by closed `(N, r)`-Lipschitz graphs,
as asserted in Theorems `ci:cover` (5.1), `cv:cover` (10.1), `cl:cover` (11.3),
and `co:cover` (16.4). -/
def CoveredByLipGraphs {C D : Type*} [TopologicalSpace C] [AddCommGroup D] [Module ℝ D]
    (diff : C → C → D) (N : ℕ) (E : Set C) : Prop :=
  ∃ (A : ℕ → Set C), (∀ n, Nonempty (LipGraphData diff N (A n))) ∧ E ⊆ ⋃ n, A n

/-! ### 5. Smooth `Q`-families of geometric objects -/

/-- A topological space `Fam` of `Q`-parameterized families `eval : Fam → Q → C`
with a closed subset `Q₀ ⊆ Q` on which families are prescribed, supporting
perturbations `G_y(q) = G(q) + χ₀(q) • y` along finite-dimensional directions
`y ∈ Y ⊆ D` (used identically in Parts I–IV for Theorems A, B, C, D and their
local/conformal/relative forms). -/
structure FamilySpace (Q C D Fam : Type*) [PseudoMetricSpace Q]
    [TopologicalSpace C] [AddCommGroup D] [Module ℝ D] [TopologicalSpace Fam] where
  /-- Affine difference on `C`. -/
  diff : C → C → D
  /-- Evaluation of a family `G ∈ Fam` at parameter `q ∈ Q`. -/
  eval : Fam → Q → C
  /-- Evaluation is jointly continuous (so `{G | G(K) ∩ A = ∅}` is open for compact `K`, closed `A`). -/
  eval_continuous : Continuous (fun p : Fam × Q => eval p.1 p.2)
  /-- The space of families is a Baire space (open subset of a closed affine subspace of a Fréchet space). -/
  baire : BaireSpace Fam
  /-- Prescribed closed subset `Q₀ ⊆ Q` (empty in Theorems A, B, C, D). -/
  Q₀ : Set Q
  Q₀_closed : IsClosed Q₀
  /-- Smooth cutoff `χ₀ : Q → ℝ` vanishing precisely on `Q₀` (`χ₀ ≡ 1` when `Q₀ = ∅`). -/
  χ₀ : Q → ℝ
  χ₀_continuous : Continuous χ₀
  χ₀_nonneg : ∀ q, 0 ≤ χ₀ q
  χ₀_zero_iff : ∀ q, χ₀ q = 0 ↔ q ∈ Q₀
  /-- `χ₀` is Lipschitz on `Q`. -/
  χ₀_lip : ∃ L : NNReal, LipschitzWith L χ₀
  /-- Perturbation of a family `G` by `χ₀(q) • embY(y)` for small `y ∈ ℝ^m`:
  stays in `Fam`, converges to `G` as `y → 0`, and acts as `G(q) + χ₀(q) • embY(y)` on `C`. -/
  perturb : ∀ {m : ℕ} (sp : FinDimSplitting D m) (G : Fam),
    ∃ (ρ : ℝ), 0 < ρ ∧
    ∃ (G_pert : EuclideanSpace ℝ (Fin m) → Fam),
      ContinuousAt G_pert 0 ∧
      G_pert 0 = G ∧
      (∀ y₁ y₂, ‖y₁‖ ≤ ρ → ‖y₂‖ ≤ ρ → ∀ q₁ q₂ : Q,
        sp.prY (diff (eval (G_pert y₁) q₁) (eval (G_pert y₂) q₂)) =
          sp.prY (diff (eval G q₁) (eval G q₂)) + χ₀ q₁ • y₁ - χ₀ q₂ • y₂) ∧
      (∀ y₁ y₂, ‖y₁‖ ≤ ρ → ‖y₂‖ ≤ ρ → ∀ q₁ q₂ : Q,
        sp.prZ (diff (eval (G_pert y₁) q₁) (eval (G_pert y₂) q₂)) =
          sp.prZ (diff (eval G q₁) (eval G q₂))) ∧
      (∃ L_G : ℝ, 0 ≤ L_G ∧ ∀ q₁ q₂ : Q,
        ‖sp.prY (diff (eval G q₁) (eval G q₂))‖ ≤ L_G * dist q₁ q₂ ∧
        sp.snorm (sp.prZ (diff (eval G q₁) (eval G q₂))) ≤ L_G * dist q₁ q₂)

end GenericRigidity
