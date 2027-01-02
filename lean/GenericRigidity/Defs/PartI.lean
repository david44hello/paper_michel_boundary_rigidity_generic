-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GenericRigidity.Defs.Core
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Part I Definitions: Simple Metrics and Boundary Rigidity (`thm:A`, `ci:*`)

Defines the abstract geometric context and operator/oscillatory interfaces for Part I
of the paper (Sections 3–5):
- Simple metrics `S` on a closed `n`-ball `M` (`n ≥ 3`), boundary distance `d_g`
- Geodesic space `G`, normal Jacobi fields `J^g(t)`, Lagrangian subspaces `V_t^g(z)`,
  shared symplectic form `ω`, X-ray transform `I_g`, matched tensors `T(g, g')`
- Isometric over `O` (`ci:over`) and boundary rigidity (`BoundaryRigid`)
- Operator inputs for Stefanov–Uhlmann [SU1, SU2] (F1)–(F3) and one-note oscillatory
  pairing interface (`OneNoteData`)
-/

@[expose] public section

noncomputable section

open scoped Topology
open Set Filter

namespace GenericRigidity.PartI

/-- Abstract geometric ambient data for Part I (simple metrics on a compact `n`-ball `M`,
`n ≥ 3`). Concrete Riemannian-manifold instantiation of this structure (geodesic flow,
boundary distance, and boundary-normal completion) is outside current Mathlib. -/
structure SimpleMetricContext (n : ℕ) where
  hn : 3 ≤ n
  /-- Space of simple metrics `S` with the `C^∞` topology (metrizable, separable). -/
  Metric : Type
  [topMetric : MetricSpace Metric]
  [sepMetric : TopologicalSpace.SeparableSpace Metric]
  /-- Ambient tensor Fréchet space `C^∞(M; S² T* M)`. -/
  Tensor : Type
  [addTensor : AddCommGroup Tensor]
  [modTensor : Module ℝ Tensor]
  [topTensor : TopologicalSpace Tensor]
  /-- Affine difference `g₁ - g₂` in `Tensor`. -/
  diff : Metric → Metric → Tensor
  /-- Boundary distance function equality `d_g = d_{g'}`. -/
  sameBoundaryDist : Metric → Metric → Prop
  sameBoundaryDist_refl : ∀ g, sameBoundaryDist g g
  sameBoundaryDist_symm : ∀ g g', sameBoundaryDist g g' → sameBoundaryDist g' g
  /-- Interior open subsets `O ⊆ M°`. -/
  OpenSet : Type
  interiorAll : OpenSet
  /-- Compact subsets `K ⊆ O`. -/
  CompactIn : OpenSet → Type
  /-- Smooth functions supported in compact `K`. -/
  FunK : ∀ {O : OpenSet}, CompactIn O → Type
  [addFunK : ∀ {O} (K : CompactIn O), AddCommGroup (FunK K)]
  [modFunK : ∀ {O} (K : CompactIn O), Module ℝ (FunK K)]
  /-- Multiplication `u ↦ u • g` into tensors. -/
  scaleMetric : ∀ {O} {K : CompactIn O}, Metric → FunK K →ₗ[ℝ] Tensor
  /-- Matched tensor predicate `h ∈ T(g, g')` (`I_{g'} h' = I_g h`). -/
  Matched : Metric → Metric → Submodule ℝ Tensor
  /-- `g'` is isometric to `g` over open `O ⊆ M°` (`ci:over`). -/
  IsometricOver : OpenSet → Metric → Metric → Prop
  /-- Global boundary rigidity: `∃ ψ` with `ψ|_{∂M} = id` and `g = ψ^* g'`. -/
  BoundaryIsometric : Metric → Metric → Prop
  /-- Equivalence of `IsometricOver interiorAll` and `BoundaryIsometric` (completion +
  boundary normal exponential smoothness at the end of `ci:pair`). -/
  isometricOver_all_iff : ∀ g g', sameBoundaryDist g g' →
    (IsometricOver interiorAll g g' ↔ BoundaryIsometric g g')
  /-- Conformal subspace `D ⊆ Tensor` and open subset `C ⊆ Metric` (case (i): full `S`,
  case (ii): `e^{2φ} g₀`, `φ ∈ A(O)`). -/
  Subspace : OpenSet → Type
  [addSub : ∀ O, AddCommGroup (Subspace O)]
  [modSub : ∀ O, Module ℝ (Subspace O)]
  subIncl : ∀ O, Subspace O →ₗ[ℝ] Tensor
  metricSet : OpenSet → Set Metric
  /-- Smooth tensors with compact support in `O`. -/
  SupportedIn : OpenSet → Set Tensor

attribute [instance] SimpleMetricContext.topMetric SimpleMetricContext.sepMetric
  SimpleMetricContext.addTensor SimpleMetricContext.modTensor SimpleMetricContext.topTensor
  SimpleMetricContext.addFunK SimpleMetricContext.modFunK
  SimpleMetricContext.addSub SimpleMetricContext.modSub

/-- Boundary rigidity of a simple metric `g` (Michel 1981): every simple metric `g'`
with the same boundary distance function is boundary-fixing isometric to `g`. -/
def BoundaryRigid {n : ℕ} (ctx : SimpleMetricContext n) (g : ctx.Metric) : Prop :=
  ∀ g' : ctx.Metric, ctx.sameBoundaryDist g g' → ctx.BoundaryIsometric g g'

/-- Local rigidity of `g` over `O ⊆ M°`: every simple metric `g'` with `d_{g'} = d_g`
is isometric to `g` over `O`. -/
def RigidOver {n : ℕ} (ctx : SimpleMetricContext n) (O : ctx.OpenSet) (g : ctx.Metric) : Prop :=
  ∀ g' : ctx.Metric, ctx.sameBoundaryDist g g' → ctx.IsometricOver O g g'

/-- The set of exceptional metrics in `C` over `O` (not rigid over `O`). -/
def ExceptionalOver {n : ℕ} (ctx : SimpleMetricContext n) (O : ctx.OpenSet) : Set ctx.Metric :=
  {g ∈ ctx.metricSet O | ¬ RigidOver ctx O g}

/-- The finite-codimension hypothesis (a) of Theorem `ci:pair` (3.3):
for every compact `K ⊆ O`, `{u ∈ C_K^∞(M) : u g ∈ T(g, g')}` has finite codimension in `C_K^∞(M)`. -/
def PairFiniteCodim {n : ℕ} (ctx : SimpleMetricContext n) (O : ctx.OpenSet)
    (g g' : ctx.Metric) : Prop :=
  letI := ctx.addTensor
  letI := ctx.modTensor
  ∀ K : ctx.CompactIn O,
    letI := ctx.addFunK K
    letI := ctx.modFunK K
    HasFiniteCodim ((ctx.Matched g g').comap (ctx.scaleMetric g (K := K)))

/-- Condition (b) of Theorem `ci:pair` (3.3): every `h ∈ C_c^∞(O; S² T* M)` has a match. -/
def PairAllMatched {n : ℕ} (ctx : SimpleMetricContext n) (O : ctx.OpenSet)
    (g g' : ctx.Metric) : Prop :=
  ∀ h ∈ ctx.SupportedIn O, h ∈ ctx.Matched g g'

/-- **Normal-operator & Stefanov–Uhlmann [SU1, SU2] external inputs (F1)–(F3)**
for a simple metric `g` on `M ⊂ M₁`, parameterized on a Hilbert space `H` (`L²(M)`)
and target normed space `Y` (`H̃²(M₁)`). -/
structure SUOperatorInputs (H Y : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- Solenoidal (divergence-free) subspace `{f : δ_{c_i} f = 0}` along converging `c_i → g`. -/
  divFreeSeq : ℕ → Submodule ℝ H
  /-- Normal operators `N_{g_i} : H → Y`. -/
  N_seq : ℕ → H →ₗ[ℝ] Y
  /-- Solenoidal projections `S_{g_i}` from (F1) [SU1, SU2]. -/
  S_seq : ℕ → H →ₗ[ℝ] H
  /-- Bounded parametrices `Q_{g_i} : Y →L H` from (F2) [SU2]. -/
  Q_seq : ℕ → Y →L[ℝ] H
  /-- Compact remainders `R_{g_i} → R_g` from (F2) [SU2]. -/
  R_seq : ℕ → H →L[ℝ] H
  R_lim : H →L[ℝ] H
  R_compact : IsCompactOperator R_lim
  R_tendsto : Tendsto R_seq atTop (𝓝 R_lim)
  Q_bounded : ∃ M : ℝ, ∀ i, ‖Q_seq i‖ ≤ M
  /-- Parametrix identity (F2): `Q_{g_i} N_{g_i} f = S_{g_i} f + R_{g_i} f`. -/
  parametrix : ∀ i f, f ∈ divFreeSeq i → Q_seq i (N_seq i f) = S_seq i f + R_seq i f
  /-- Solenoidal continuity (F1): `‖f - S_{g_i} f‖ ≤ α_i ‖f‖` with `α_i → 0`. -/
  solenoidal_approx : ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧
    ∀ i f, f ∈ divFreeSeq i → ‖f - S_seq i f‖ ≤ α i * ‖f‖
  /-- Limit kernel `K_g = {f : δ_g f = 0, I_g f = 0}`. -/
  kernel : Submodule ℝ H
  /-- `f ∈ K_g` implies `f = -R_g f` (from (F2) with `N_g f = 0` and `S_g f = f`). -/
  kernel_le_fixed : kernel ≤ LinearMap.ker ((ContinuousLinearMap.id ℝ H + R_lim).toLinearMap)
  /-- Passing to the limit along `f_n ∈ divFreeSeq (φ n)` with `N (φ n) f_n → 0` lands in `K_g`. -/
  limit_in_kernel : ∀ (φ : ℕ → ℕ) (f_seq : ℕ → H) (f : H), StrictMono φ →
    (∀ k, f_seq k ∈ divFreeSeq (φ k)) →
    Tendsto f_seq atTop (𝓝 f) →
    Tendsto (fun k => N_seq (φ k) (f_seq k)) atTop (𝓝 0) → f ∈ kernel

/-- **One-Note Oscillatory Analysis Input (Part I, `ci:zero`):**
Packages ONLY the classical stationary-phase (`ci:wkb`, `ci:dS`) and non-stationary-phase
(`sup |F_λ| ≤ C_ν λ^{-ν}` when `J^{g'}` is nowhere zero) estimates, together with
the match norm bound `‖h'_λ‖ ≤ C λ²` from Lemma `ci:bound`. The finite-codimension
linear combination, pigeonhole subsequence extraction, and asymptotic contradiction
are PROVED in Lean (`ci_zero`). -/
structure OneNoteData (m : ℕ) {E : Type*} [AddCommGroup E] [Module ℂ E] (T : Submodule ℂ E) where
  /-- The `m + 1` oscillatory test functions `u_j(λ) = a_j e^{i λ φ_j}` for each `λ ≥ 1`. -/
  testFun : ℝ → Fin (m + 1) → E
  /-- Stationary-phase lower bound `c > 0` and match-times-nonstationary upper constant `C`. -/
  c_stat : ℝ
  hc_stat : 0 < c_stat
  C_upper : ℝ
  /-- For any `λ ≥ 1`, any `c : Fin (m + 1) → ℂ` with `max |c_j| = 1`, `|c_j| = 1`, and
  `∑ c_k u_k(λ) ∈ T`, stationary phase on `W_j` plus Cauchy–Schwarz against the
  non-stationary phase `F_λ` (`ν = 3`) yields `c_stat * λ^(-1/2) ≤ C_upper * λ^(-1)`. -/
  pairing_est : ∀ (lam : ℝ), 1 ≤ lam →
    ∀ (coeff : Fin (m + 1) → ℂ) (j : Fin (m + 1)),
      (∀ k, ‖coeff k‖ ≤ 1) → ‖coeff j‖ = 1 →
      (∑ k, coeff k • testFun lam k) ∈ T →
      c_stat * lam ^ (-(1 : ℝ) / 2) ≤ C_upper * lam ^ (-(1 : ℝ))

end GenericRigidity.PartI
