-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GenericRigidity.Defs.Core
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Part III Definitions: Closed Anosov Manifolds and Marked Length Spectrum (`thm:C`, `cl:*`)

Defines the abstract geometric context for Part III of the paper (Sections 11–14):
- Closed connected smooth `n`-manifold `S` (`n ≥ 3`) carrying Anosov metrics `A(S)`
- Marked length spectrum and partners `(M', g', ψ)` with `ψ : π₁(S) ≃ π₁(M')`
- Rigidity and local rigidity over an open set `O ⊆ S` (`ψ`-equivariant isometric
  immersion `Θ : Õ → X'` with `dΘ = Ψ`)
- Conformal and full tensor spaces `D`, `C`, matched tensors `T(g, g')`, gauge slices `P_c`
-/

@[expose] public section

noncomputable section

open scoped Topology
open Set Filter

namespace GenericRigidity.PartIII

/-- Geometric ambient context for Part III (Marked length spectrum rigidity for closed
Anosov manifolds of dimension `n ≥ 3`). -/
structure AnosovContext (n : ℕ) where
  hn : 3 ≤ n
  /-- Space `A(S)` of Anosov metrics on `S` with the `C^∞` topology. -/
  Metric : Type
  [topMetric : MetricSpace Metric]
  [sepMetric : TopologicalSpace.SeparableSpace Metric]
  /-- Ambient tensor space `C^∞(S; S² T* S)`. -/
  Tensor : Type
  [addTensor : AddCommGroup Tensor]
  [modTensor : Module ℝ Tensor]
  [topTensor : TopologicalSpace Tensor]
  diff : Metric → Metric → Tensor
  /-- Nonempty open subsets `O ⊆ S`, with `wholeManifold` representing `O = S`. -/
  OpenSet : Type
  wholeManifold : OpenSet
  /-- Compact subsets `K ⊆ O`. -/
  CompactIn : OpenSet → Type
  FunK : ∀ {O : OpenSet}, CompactIn O → Type
  [addFunK : ∀ {O} (K : CompactIn O), AddCommGroup (FunK K)]
  [modFunK : ∀ {O} (K : CompactIn O), Module ℝ (FunK K)]
  scaleMetric : ∀ {O} {K : CompactIn O}, Metric → FunK K →ₗ[ℝ] Tensor
  /-- Partners `(M', g', ψ)` of a metric `g ∈ A(S)`. -/
  Partner : Metric → Type
  /-- Smooth tensors with support in `O`. -/
  SupportedIn : OpenSet → Set Tensor
  /-- Matched tensor subspace `T(g, partner)` (`cl:match`). -/
  Matched : ∀ (g : Metric), Partner g → Submodule ℝ Tensor
  /-- Condition (c) of Theorem `cl:pair` (11.4): `∃ Θ : Õ → X'` `ψ`-equivariant
  isometric immersion with `dΘ = Ψ` on `SÕ`. -/
  IsometricImmersionWithConj : ∀ (O : OpenSet) (g : Metric), Partner g → Prop
  /-- Rigidity over `O`: `∃ Θ : Õ → X'` `ψ`-equivariant isometric immersion. -/
  IsometricImmersionOver : ∀ (O : OpenSet) (g : Metric), Partner g → Prop
  /-- Global marked isometry `(S, g) → (M', g')` inducing `ψ` up to conjugacy (note:
  homotopic to `id` when `M' = S, ψ = id`, NOT claimed isotopic). -/
  MarkedIsometric : ∀ (g : Metric), Partner g → Prop
  immersion_of_withConj : ∀ O g p,
    IsometricImmersionWithConj O g p → IsometricImmersionOver O g p
  /-- For `O = S`, `IsometricImmersionWithConj wholeManifold` is equivalent to `MarkedIsometric`
  (complete simply connected local isometry is an isometry; converse by uniqueness of `Ψ` up to
  time shift and `Ψ(-v) = -Ψ(v)`). -/
  withConj_whole_iff : ∀ g p,
    IsometricImmersionWithConj wholeManifold g p ↔ MarkedIsometric g p
  /-- Subset `C ⊆ A(S)` of Anosov metrics in case (i) or conformal case (ii). -/
  metricSet : OpenSet → Set Metric

attribute [instance] AnosovContext.topMetric AnosovContext.sepMetric
  AnosovContext.addTensor AnosovContext.modTensor AnosovContext.topTensor
  AnosovContext.addFunK AnosovContext.modFunK

/-- A metric `g ∈ A(S)` is **rigid over `O`** if every partner admits a `ψ`-equivariant
isometric immersion `Õ → X'`. -/
def RigidOver {n : ℕ} (ctx : AnosovContext n) (O : ctx.OpenSet) (g : ctx.Metric) : Prop :=
  ∀ p : ctx.Partner g, ctx.IsometricImmersionOver O g p

/-- A metric `g ∈ A(S)` is **rigid** (Theorem `thm:C`, `cl:fam`) if every partner is
marked-isometric to `(S, g)` inducing `ψ` up to conjugacy. -/
def MarkedRigid {n : ℕ} (ctx : AnosovContext n) (g : ctx.Metric) : Prop :=
  ∀ p : ctx.Partner g, ctx.MarkedIsometric g p

/-- Condition (a) of Theorem `cl:pair` (11.4). -/
def PairFiniteCodim {n : ℕ} (ctx : AnosovContext n) (O : ctx.OpenSet)
    (g : ctx.Metric) (p : ctx.Partner g) : Prop :=
  letI := ctx.addTensor
  letI := ctx.modTensor
  ∀ K : ctx.CompactIn O,
    letI := ctx.addFunK K
    letI := ctx.modFunK K
    HasFiniteCodim ((ctx.Matched g p).comap (ctx.scaleMetric g (K := K)))

/-- Condition (b) of Theorem `cl:pair` (11.4). -/
def PairAllMatched {n : ℕ} (ctx : AnosovContext n) (O : ctx.OpenSet)
    (g : ctx.Metric) (p : ctx.Partner g) : Prop :=
  ∀ h ∈ ctx.SupportedIn O, h ∈ ctx.Matched g p

/-- Set of non-rigid metrics in `C` over `O`. -/
def NonRigidOver {n : ℕ} (ctx : AnosovContext n) (O : ctx.OpenSet) : Set ctx.Metric :=
  {g ∈ ctx.metricSet O | ¬ RigidOver ctx O g}

end GenericRigidity.PartIII
