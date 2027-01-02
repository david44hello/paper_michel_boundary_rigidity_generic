-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GenericRigidity.Defs.Core
public import GenericRigidity.Defs.PartI
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Part II Definitions: Lens Data and Regular Metrics (`thm:B`, `cv:*`)

Defines the abstract geometric context for Part II of the paper (Sections 6–10):
- Compact connected `n`-manifold `M` (`n ≥ 3`) with nonempty strictly convex boundary
- Lens data `(ℓ_g, σ_g)` on non-trapped geodesics `G_g ⊆ B_g`
- Complete open sets `D ⊆ G_g` and regular metrics `R(M) ⊆ C(M)`
- Contact form `θ`, symplectic form `ω = -dθ`, Lagrangian subspaces `V_t(z), V'_s(z)`
- Scalar invariants `F_g = (Δ_g^j Scal_g)_{j < N}`
-/

@[expose] public section

noncomputable section

open scoped Topology
open Set Filter

namespace GenericRigidity.PartII

/-- Geometric ambient context for Part II (Lens rigidity on compact connected `n`-manifolds
with nonempty strictly convex boundary, `n ≥ 3`). -/
structure LensMetricContext (n : ℕ) where
  hn : 3 ≤ n
  /-- Space `C(M)` of smooth metrics on `M` with strictly convex boundary. -/
  Metric : Type
  [topMetric : MetricSpace Metric]
  [sepMetric : TopologicalSpace.SeparableSpace Metric]
  /-- Open subset `R(M) ⊆ C(M)` of regular metrics. -/
  RegularSet : Set Metric
  isOpen_regular : IsOpen RegularSet
  /-- Ambient tensor Fréchet space `C^∞(M; S² T* M)`. -/
  Tensor : Type
  [addTensor : AddCommGroup Tensor]
  [modTensor : Module ℝ Tensor]
  [topTensor : TopologicalSpace Tensor]
  diff : Metric → Metric → Tensor
  /-- Comparison manifolds `(M', g')` with strictly convex boundary, boundary identification `f`,
  and open set `D ⊆ G_g`. -/
  Comparison : Type
  /-- `g'` is a regular metric on `M'`. -/
  compRegular : Comparison → Prop
  /-- `g` and `(M', g')` have the same lens data on `D` with respect to `f`,
  and `f̂(D)` is complete for `g'`. -/
  SameLensOnComplete : Metric → Comparison → Prop
  /-- Full lens data equality `D = G_g`, `f̂(G_g) = G_{g'}` with `g'` regular. -/
  SameFullLens : Metric → Comparison → Prop
  /-- If `g'` is regular and `SameFullLens g comp`, then `SameLensOnComplete g comp`
  (since `G_{g'}` is complete for a regular metric `g'`). -/
  complete_of_full_regular : ∀ g comp, compRegular comp → SameFullLens g comp →
    SameLensOnComplete g comp
  /-- Existence of an isometry `Ξ : (M', g') → (M, g)` inducing the boundary identification `f`. -/
  BoundaryIsometric : Metric → Comparison → Prop
  /-- Exceptional pair condition (`B ≠ ∅`: some `0 ≠ J ∈ V_t(z)` has `J^{g'}` nowhere zero on `[0, ℓ(z)]`). -/
  ExceptionalPair : Metric → Comparison → Prop
  /-- The scalar-invariant map `F_g = (Δ_g^j Scal_g)_{j < N} : M → ℝ^N` is an injective immersion. -/
  InvariantsImmersion : ℕ → Metric → Prop

attribute [instance] LensMetricContext.topMetric LensMetricContext.sepMetric
  LensMetricContext.addTensor LensMetricContext.modTensor LensMetricContext.topTensor

/-- A metric `g ∈ C(M)` is **exceptional** in Part II if there exists a comparison
`(M', g', f, D)` with the same lens data on a complete set such that `(g, g')` is
exceptional (`B ≠ ∅`). -/
def ExceptionalLensMetric {n : ℕ} (ctx : LensMetricContext n) : Set ctx.Metric :=
  {g : ctx.Metric | ∃ comp, ctx.SameLensOnComplete g comp ∧ ctx.ExceptionalPair g comp}

/-- The conclusion of Theorem `cv:main` (6.1(a)) for a single metric `g ∈ C(M)`:
every comparison `(M', g', f, D)` with the same lens data on a complete `D` is
boundary-fixing isometric to `(M, g)`. -/
def LensRigidComplete {n : ℕ} (ctx : LensMetricContext n) (g : ctx.Metric) : Prop :=
  ∀ comp, ctx.SameLensOnComplete g comp → ctx.BoundaryIsometric g comp

/-- The conclusion of Theorem `thm:B` (B) and Corollary `cv:regular` (6.2) for a metric `g`:
every regular comparison `(M', g')` with the same full lens data is isometric to `(M, g)`. -/
def LensRigidRegular {n : ℕ} (ctx : LensMetricContext n) (g : ctx.Metric) : Prop :=
  ∀ comp, ctx.compRegular comp → ctx.SameFullLens g comp → ctx.BoundaryIsometric g comp

end GenericRigidity.PartII
