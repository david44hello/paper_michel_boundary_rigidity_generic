-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Standalone Challenge Statements

Standalone definitions and 59 compared theorem statements for
*Michel's (1981) Boundary Rigidity Conjecture Holds for Generic Metrics* (version 1).
Imports Mathlib only. Theorem `co:liv` (16.1, Cekic-Lefeuvre 2025 Theorem 1.3) is a cited
input and is not listed as a proved theorem here. See `README.md`, `WHAT_TO_READ.md`, and
`CLAIM_MAP.tsv` for the exact scope and explicit geometric, microlocal, and cited hypotheses.
-/

@[expose] public section

noncomputable section

open scoped Topology RealInnerProductSpace Matrix
open Set Filter MeasureTheory


namespace GenericRigidity

def IsResidual {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ Dense (U n)) ∧ (⋂ n, U n) ⊆ S

def HasFiniteCodim {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Submodule ℝ E) : Prop :=
  Module.Finite ℝ (E ⧸ T)

def HasCodimLe {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Submodule ℝ E) (m : ℕ) : Prop :=
  Module.Finite ℝ (E ⧸ T) ∧ Module.finrank ℝ (E ⧸ T) ≤ m

def HasInfiniteCodim {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Submodule ℝ E) : Prop :=
  ¬ HasFiniteCodim T

structure CompactParamManifold (Q : Type*) [PseudoMetricSpace Q] (k : ℕ) where
  compact : CompactSpace Q
  numCharts : ℕ
  chartDom : Fin numCharts → Set (EuclideanSpace ℝ (Fin k))
  chartMap : Fin numCharts → EuclideanSpace ℝ (Fin k) → Q
  chartLip : ∀ i, ∃ K : NNReal, LipschitzOnWith K (chartMap i) (chartDom i)
  chartCover : ∀ q : Q, ∃ i : Fin numCharts, ∃ x ∈ chartDom i, chartMap i x = q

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

def CoveredByLipGraphs {C D : Type*} [TopologicalSpace C] [AddCommGroup D] [Module ℝ D]
    (diff : C → C → D) (N : ℕ) (E : Set C) : Prop :=
  ∃ (A : ℕ → Set C), (∀ n, Nonempty (LipGraphData diff N (A n))) ∧ E ⊆ ⋃ n, A n

structure FamilySpace (Q C D Fam : Type*) [PseudoMetricSpace Q]
    [TopologicalSpace C] [AddCommGroup D] [Module ℝ D] [TopologicalSpace Fam] where
  diff : C → C → D
  eval : Fam → Q → C
  eval_continuous : Continuous (fun p : Fam × Q => eval p.1 p.2)
  baire : BaireSpace Fam
  Q₀ : Set Q
  Q₀_closed : IsClosed Q₀
  χ₀ : Q → ℝ
  χ₀_continuous : Continuous χ₀
  χ₀_nonneg : ∀ q, 0 ≤ χ₀ q
  χ₀_zero_iff : ∀ q, χ₀ q = 0 ↔ q ∈ Q₀
  χ₀_lip : ∃ L : NNReal, LipschitzWith L χ₀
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

namespace GenericRigidity.PartI

structure SimpleMetricContext (n : ℕ) where
  hn : 3 ≤ n
  Metric : Type
  [topMetric : MetricSpace Metric]
  [sepMetric : TopologicalSpace.SeparableSpace Metric]
  Tensor : Type
  [addTensor : AddCommGroup Tensor]
  [modTensor : Module ℝ Tensor]
  [topTensor : TopologicalSpace Tensor]
  diff : Metric → Metric → Tensor
  sameBoundaryDist : Metric → Metric → Prop
  sameBoundaryDist_refl : ∀ g, sameBoundaryDist g g
  sameBoundaryDist_symm : ∀ g g', sameBoundaryDist g g' → sameBoundaryDist g' g
  OpenSet : Type
  interiorAll : OpenSet
  CompactIn : OpenSet → Type
  FunK : ∀ {O : OpenSet}, CompactIn O → Type
  [addFunK : ∀ {O} (K : CompactIn O), AddCommGroup (FunK K)]
  [modFunK : ∀ {O} (K : CompactIn O), Module ℝ (FunK K)]
  scaleMetric : ∀ {O} {K : CompactIn O}, Metric → FunK K →ₗ[ℝ] Tensor
  Matched : Metric → Metric → Submodule ℝ Tensor
  IsometricOver : OpenSet → Metric → Metric → Prop
  BoundaryIsometric : Metric → Metric → Prop
  isometricOver_all_iff : ∀ g g', sameBoundaryDist g g' →
    (IsometricOver interiorAll g g' ↔ BoundaryIsometric g g')
  Subspace : OpenSet → Type
  [addSub : ∀ O, AddCommGroup (Subspace O)]
  [modSub : ∀ O, Module ℝ (Subspace O)]
  subIncl : ∀ O, Subspace O →ₗ[ℝ] Tensor
  metricSet : OpenSet → Set Metric
  SupportedIn : OpenSet → Set Tensor

attribute [instance] SimpleMetricContext.topMetric SimpleMetricContext.sepMetric
  SimpleMetricContext.addTensor SimpleMetricContext.modTensor SimpleMetricContext.topTensor
  SimpleMetricContext.addFunK SimpleMetricContext.modFunK
  SimpleMetricContext.addSub SimpleMetricContext.modSub

def BoundaryRigid {n : ℕ} (ctx : SimpleMetricContext n) (g : ctx.Metric) : Prop :=
  ∀ g' : ctx.Metric, ctx.sameBoundaryDist g g' → ctx.BoundaryIsometric g g'

def RigidOver {n : ℕ} (ctx : SimpleMetricContext n) (O : ctx.OpenSet) (g : ctx.Metric) : Prop :=
  ∀ g' : ctx.Metric, ctx.sameBoundaryDist g g' → ctx.IsometricOver O g g'

def ExceptionalOver {n : ℕ} (ctx : SimpleMetricContext n) (O : ctx.OpenSet) : Set ctx.Metric :=
  {g ∈ ctx.metricSet O | ¬ RigidOver ctx O g}

def PairFiniteCodim {n : ℕ} (ctx : SimpleMetricContext n) (O : ctx.OpenSet)
    (g g' : ctx.Metric) : Prop :=
  letI := ctx.addTensor
  letI := ctx.modTensor
  ∀ K : ctx.CompactIn O,
    letI := ctx.addFunK K
    letI := ctx.modFunK K
    HasFiniteCodim ((ctx.Matched g g').comap (ctx.scaleMetric g (K := K)))

def PairAllMatched {n : ℕ} (ctx : SimpleMetricContext n) (O : ctx.OpenSet)
    (g g' : ctx.Metric) : Prop :=
  ∀ h ∈ ctx.SupportedIn O, h ∈ ctx.Matched g g'

structure SUOperatorInputs (H Y : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  divFreeSeq : ℕ → Submodule ℝ H
  N_seq : ℕ → H →ₗ[ℝ] Y
  S_seq : ℕ → H →ₗ[ℝ] H
  Q_seq : ℕ → Y →L[ℝ] H
  R_seq : ℕ → H →L[ℝ] H
  R_lim : H →L[ℝ] H
  R_compact : IsCompactOperator R_lim
  R_tendsto : Tendsto R_seq atTop (𝓝 R_lim)
  Q_bounded : ∃ M : ℝ, ∀ i, ‖Q_seq i‖ ≤ M
  parametrix : ∀ i f, f ∈ divFreeSeq i → Q_seq i (N_seq i f) = S_seq i f + R_seq i f
  solenoidal_approx : ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧
    ∀ i f, f ∈ divFreeSeq i → ‖f - S_seq i f‖ ≤ α i * ‖f‖
  kernel : Submodule ℝ H
  kernel_le_fixed : kernel ≤ LinearMap.ker ((ContinuousLinearMap.id ℝ H + R_lim).toLinearMap)
  limit_in_kernel : ∀ (φ : ℕ → ℕ) (f_seq : ℕ → H) (f : H), StrictMono φ →
    (∀ k, f_seq k ∈ divFreeSeq (φ k)) →
    Tendsto f_seq atTop (𝓝 f) →
    Tendsto (fun k => N_seq (φ k) (f_seq k)) atTop (𝓝 0) → f ∈ kernel

structure OneNoteData (m : ℕ) {E : Type*} [AddCommGroup E] [Module ℂ E] (T : Submodule ℂ E) where
  testFun : ℝ → Fin (m + 1) → E
  c_stat : ℝ
  hc_stat : 0 < c_stat
  C_upper : ℝ
  pairing_est : ∀ (lam : ℝ), 1 ≤ lam →
    ∀ (coeff : Fin (m + 1) → ℂ) (j : Fin (m + 1)),
      (∀ k, ‖coeff k‖ ≤ 1) → ‖coeff j‖ = 1 →
      (∑ k, coeff k • testFun lam k) ∈ T →
      c_stat * lam ^ (-(1 : ℝ) / 2) ≤ C_upper * lam ^ (-(1 : ℝ))

end GenericRigidity.PartI

namespace GenericRigidity.PartII

structure LensMetricContext (n : ℕ) where
  hn : 3 ≤ n
  Metric : Type
  [topMetric : MetricSpace Metric]
  [sepMetric : TopologicalSpace.SeparableSpace Metric]
  RegularSet : Set Metric
  isOpen_regular : IsOpen RegularSet
  Tensor : Type
  [addTensor : AddCommGroup Tensor]
  [modTensor : Module ℝ Tensor]
  [topTensor : TopologicalSpace Tensor]
  diff : Metric → Metric → Tensor
  Comparison : Type
  compRegular : Comparison → Prop
  SameLensOnComplete : Metric → Comparison → Prop
  SameFullLens : Metric → Comparison → Prop
  complete_of_full_regular : ∀ g comp, compRegular comp → SameFullLens g comp →
    SameLensOnComplete g comp
  BoundaryIsometric : Metric → Comparison → Prop
  ExceptionalPair : Metric → Comparison → Prop
  InvariantsImmersion : ℕ → Metric → Prop

attribute [instance] LensMetricContext.topMetric LensMetricContext.sepMetric
  LensMetricContext.addTensor LensMetricContext.modTensor LensMetricContext.topTensor

def ExceptionalLensMetric {n : ℕ} (ctx : LensMetricContext n) : Set ctx.Metric :=
  {g : ctx.Metric | ∃ comp, ctx.SameLensOnComplete g comp ∧ ctx.ExceptionalPair g comp}

def LensRigidComplete {n : ℕ} (ctx : LensMetricContext n) (g : ctx.Metric) : Prop :=
  ∀ comp, ctx.SameLensOnComplete g comp → ctx.BoundaryIsometric g comp

def LensRigidRegular {n : ℕ} (ctx : LensMetricContext n) (g : ctx.Metric) : Prop :=
  ∀ comp, ctx.compRegular comp → ctx.SameFullLens g comp → ctx.BoundaryIsometric g comp

end GenericRigidity.PartII

namespace GenericRigidity.PartIII

structure AnosovContext (n : ℕ) where
  hn : 3 ≤ n
  Metric : Type
  [topMetric : MetricSpace Metric]
  [sepMetric : TopologicalSpace.SeparableSpace Metric]
  Tensor : Type
  [addTensor : AddCommGroup Tensor]
  [modTensor : Module ℝ Tensor]
  [topTensor : TopologicalSpace Tensor]
  diff : Metric → Metric → Tensor
  OpenSet : Type
  wholeManifold : OpenSet
  CompactIn : OpenSet → Type
  FunK : ∀ {O : OpenSet}, CompactIn O → Type
  [addFunK : ∀ {O} (K : CompactIn O), AddCommGroup (FunK K)]
  [modFunK : ∀ {O} (K : CompactIn O), Module ℝ (FunK K)]
  scaleMetric : ∀ {O} {K : CompactIn O}, Metric → FunK K →ₗ[ℝ] Tensor
  Partner : Metric → Type
  SupportedIn : OpenSet → Set Tensor
  Matched : ∀ (g : Metric), Partner g → Submodule ℝ Tensor
  IsometricImmersionWithConj : ∀ (O : OpenSet) (g : Metric), Partner g → Prop
  IsometricImmersionOver : ∀ (O : OpenSet) (g : Metric), Partner g → Prop
  MarkedIsometric : ∀ (g : Metric), Partner g → Prop
  immersion_of_withConj : ∀ O g p,
    IsometricImmersionWithConj O g p → IsometricImmersionOver O g p
  withConj_whole_iff : ∀ g p,
    IsometricImmersionWithConj wholeManifold g p ↔ MarkedIsometric g p
  metricSet : OpenSet → Set Metric

attribute [instance] AnosovContext.topMetric AnosovContext.sepMetric
  AnosovContext.addTensor AnosovContext.modTensor AnosovContext.topTensor
  AnosovContext.addFunK AnosovContext.modFunK

def RigidOver {n : ℕ} (ctx : AnosovContext n) (O : ctx.OpenSet) (g : ctx.Metric) : Prop :=
  ∀ p : ctx.Partner g, ctx.IsometricImmersionOver O g p

def MarkedRigid {n : ℕ} (ctx : AnosovContext n) (g : ctx.Metric) : Prop :=
  ∀ p : ctx.Partner g, ctx.MarkedIsometric g p

def PairFiniteCodim {n : ℕ} (ctx : AnosovContext n) (O : ctx.OpenSet)
    (g : ctx.Metric) (p : ctx.Partner g) : Prop :=
  letI := ctx.addTensor
  letI := ctx.modTensor
  ∀ K : ctx.CompactIn O,
    letI := ctx.addFunK K
    letI := ctx.modFunK K
    HasFiniteCodim ((ctx.Matched g p).comap (ctx.scaleMetric g (K := K)))

def PairAllMatched {n : ℕ} (ctx : AnosovContext n) (O : ctx.OpenSet)
    (g : ctx.Metric) (p : ctx.Partner g) : Prop :=
  ∀ h ∈ ctx.SupportedIn O, h ∈ ctx.Matched g p

def NonRigidOver {n : ℕ} (ctx : AnosovContext n) (O : ctx.OpenSet) : Set ctx.Metric :=
  {g ∈ ctx.metricSet O | ¬ RigidOver ctx O g}

end GenericRigidity.PartIII

namespace GenericRigidity.PartIV

inductive ConnectionCase
  | holonomy
  | spectrum
  deriving DecidableEq

structure ConnectionContext (n : ℕ) where
  hn : 3 ≤ n
  SimpleLengthSpectrum : Prop
  Conn : Type
  [topConn : MetricSpace Conn]
  [sepConn : TopologicalSpace.SeparableSpace Conn]
  Form : Type
  [addForm : AddCommGroup Form]
  [modForm : Module ℝ Form]
  [topForm : TopologicalSpace Form]
  diff : Conn → Conn → Form
  OtherConn : Type
  OpenSet : Type
  wholeManifold : OpenSet
  CompactIn : OpenSet → Type
  FormK : ∀ {O : OpenSet}, CompactIn O → Type
  [addFormK : ∀ {O} (K : CompactIn O), AddCommGroup (FormK K)]
  [modFormK : ∀ {O} (K : CompactIn O), Module ℝ (FormK K)]
  inclK : ∀ {O} {K : CompactIn O}, FormK K →ₗ[ℝ] Form
  SamePrimitiveTraces : Conn → OtherConn → Prop
  SameLaplacianSpectrum : Conn → OtherConn → Prop
  GaugeEquivOver : OpenSet → Conn → OtherConn → Prop
  ConjGaugeEquivOver : OpenSet → Conn → OtherConn → Prop
  HasPartner : ConnectionCase → Conn → OtherConn → Prop
  Matched : ConnectionCase → Conn → OtherConn → Submodule ℝ Form
  connSet : OpenSet → Set Conn

attribute [instance] ConnectionContext.topConn ConnectionContext.sepConn
  ConnectionContext.addForm ConnectionContext.modForm ConnectionContext.topForm
  ConnectionContext.addFormK ConnectionContext.modFormK

structure CekicLefeuvreLivsicInput {n : ℕ} (ctx : ConnectionContext n) where
  livsic_holonomy : ∀ (conn₁ : ctx.Conn) (conn₂ : ctx.OtherConn),
    ctx.SamePrimitiveTraces conn₁ conn₂ → ctx.HasPartner .holonomy conn₁ conn₂
  duistermaat_guillemin_and_livsic :
    ctx.SimpleLengthSpectrum →
    ∀ (conn₁ : ctx.Conn) (conn₂ : ctx.OtherConn),
      ctx.SameLaplacianSpectrum conn₁ conn₂ → ctx.HasPartner .spectrum conn₁ conn₂

def TraceRigidOver {n : ℕ} (ctx : ConnectionContext n) (O : ctx.OpenSet) (conn : ctx.Conn) : Prop :=
  ∀ conn' : ctx.OtherConn, ctx.SamePrimitiveTraces conn conn' → ctx.GaugeEquivOver O conn conn'

def SpecRigidOver {n : ℕ} (ctx : ConnectionContext n) (O : ctx.OpenSet) (conn : ctx.Conn) : Prop :=
  ∀ conn' : ctx.OtherConn, ctx.SameLaplacianSpectrum conn conn' →
    ctx.GaugeEquivOver O conn conn' ∨ ctx.ConjGaugeEquivOver O conn conn'

def ExceptionalConn {n : ℕ} (ctx : ConnectionContext n) (c : ConnectionCase) (O : ctx.OpenSet) :
    Set ctx.Conn :=
  match c with
  | .holonomy => {conn ∈ ctx.connSet O | ¬ TraceRigidOver ctx O conn}
  | .spectrum => {conn ∈ ctx.connSet O | ¬ SpecRigidOver ctx O conn}

def PairFiniteCodim {n : ℕ} (ctx : ConnectionContext n) (c : ConnectionCase) (O : ctx.OpenSet)
    (conn : ctx.Conn) (conn' : ctx.OtherConn) : Prop :=
  letI := ctx.addForm
  letI := ctx.modForm
  ∀ K : ctx.CompactIn O,
    letI := ctx.addFormK K
    letI := ctx.modFormK K
    HasFiniteCodim ((ctx.Matched c conn conn').comap (ctx.inclK (K := K)))

end GenericRigidity.PartIV

namespace GenericRigidity

theorem isResidual_avoid_coveredByLipGraphs {Q C D Fam : Type*}
    [PseudoMetricSpace Q] [TopologicalSpace C] [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace Fam] {k : ℕ}
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q C D Fam)
    {E : Set C} (hcov : CoveredByLipGraphs F.diff (k + 1) E) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → F.eval G q ∉ E} := by sorry

theorem exists_linearIndependent_mod_of_hasInfiniteCodim
    {D : Type*} [AddCommGroup D] [Module ℝ D] {T : Submodule ℝ D}
    (hinf : HasInfiniteCodim T) (m : ℕ) :
    ∃ v : Fin m → D, LinearIndependent ℝ (Submodule.mkQ T ∘ v) := by sorry

theorem lipGraphData_closure {C D : Type*} [TopologicalSpace C] [FirstCountableTopology C]
    [AddCommGroup D] [Module ℝ D] {diff : C → C → D} {N r : ℕ}
    (split : FinDimSplitting D (N + r))
    (hcontY : Continuous (fun p : C × C => split.prY (diff p.1 p.2)))
    (hcontZ : Continuous (fun p : C × C => split.snorm (split.prZ (diff p.1 p.2))))
    {A₀ : Set C} (θ₀ : C → EuclideanSpace ℝ (Fin r))
    (M : ℝ) (hM : ∀ g ∈ A₀, ‖θ₀ g‖ ≤ M)
    (C_lip : ℝ) (hC_nn : 0 ≤ C_lip)
    (hlip : ∀ g₁ ∈ A₀, ∀ g₂ ∈ A₀,
      ‖split.prY (diff g₁ g₂)‖ ≤
        C_lip * (split.snorm (split.prZ (diff g₁ g₂)) + ‖θ₀ g₁ - θ₀ g₂‖)) :
    Nonempty (LipGraphData diff N (closure A₀)) := by sorry

theorem exists_nonempty_interior_of_finite_closed_cover {X ι : Type*} [TopologicalSpace X]
    {U : Set X} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (s : Finset ι) (A : ι → Set X) (hA_closed : ∀ i ∈ s, IsClosed (A i))
    (hcov : U ⊆ ⋃ i ∈ s, A i) :
    ∃ i ∈ s, (interior (A i ∩ U)).Nonempty := by sorry

theorem bilinear_eq_of_quad_eq_on_open {n : ℕ}
    (B₁ B₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    (h1 : ∀ u v, B₁ u v = B₁ v u) (h2 : ∀ u v, B₂ u v = B₂ v u)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (heq : ∀ v ∈ U, B₁ v v = B₂ v v) :
    ∀ u v, B₁ u v = B₂ u v := by sorry

theorem surjective_of_lower_triangular {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (L : E →ₗ[ℝ] (Fin N → ℝ)) (φ : Fin N → E)
    (htri : ∀ i j : Fin N, i < j → L (φ j) i = 0)
    (hdiag : ∀ j : Fin N, L (φ j) j ≠ 0) :
    Function.Surjective L := by sorry

theorem const_on_equator_of_const_off_hyperplane {n : ℕ} (hn : 3 ≤ n) {α : Type*}
    [TopologicalSpace α] [T2Space α]
    (ξ w : EuclideanSpace ℝ (Fin n)) (hξ : ξ ≠ 0) (hw : w ≠ 0) (hξw : ⟪ξ, w⟫ = 0)
    (M : EuclideanSpace ℝ (Fin n) → α)
    (hM_cont : ContinuousOn M {v | ‖v‖ = 1 ∧ ⟪ξ, v⟫ = 0})
    (c : α)
    (hM_eq : ∀ v, ‖v‖ = 1 → ⟪ξ, v⟫ = 0 → ⟪w, v⟫ ≠ 0 → M v = c) :
    ∀ v, ‖v‖ = 1 → ⟪ξ, v⟫ = 0 → M v = c := by sorry

theorem case_s_sign_split {r : ℕ} (hr : 1 ≤ r) (s : ℝ)
    (I_hat p p_inv : Matrix (Fin (r + r)) (Fin (r + r)) ℂ)
    (hp_inv : p_inv * p = 1) (hp_right : p * p_inv = 1)
    (hI_sq : I_hat * I_hat = -(1 : Matrix (Fin (r + r)) (Fin (r + r)) ℂ))
    (hconj : p_inv * I_hat * p = (s : ℂ) • I_hat) :
    s = 1 ∨ s = -1 := by sorry

end GenericRigidity

namespace GenericRigidity.PartI

theorem ci_reg_b {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (inp : SUOperatorInputs H Y) :
    FiniteDimensional ℝ inp.kernel := by sorry

theorem ci_reg_c {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}
    (inp : SUOperatorInputs H Y)
    (Λ : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (hΛ_inj : ∀ f ∈ inp.kernel, Λ f = 0 → f = 0) :
    ∃ (C : ℝ) (i₀ : ℕ), 0 < C ∧
      ∀ i ≥ i₀, ∀ f ∈ inp.divFreeSeq i, ‖f‖ ≤ C * (‖inp.N_seq i f‖ + ‖Λ f‖) := by sorry

theorem ci_bound {E H W : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [FirstCountableTopology E] [ContinuousSub E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
    (I_g : E →ₗ[ℝ] W) (hIg_cont : Continuous I_g)
    (I_g' : H →L[ℝ] W)
    (snormC2 : E → ℝ) (hsnorm_cont : Continuous snormC2) (hsnorm_zero : snormC2 0 = 0)
    (C_K : ℝ) (_hCK_nn : 0 ≤ C_K)
    (T : Submodule ℝ E) (hT : ∀ h : E, h ∈ T ↔ ∃ p : H, I_g' p = I_g h)
    (hcoer_orth : ∀ h : E, ∀ p : H, I_g' p = I_g h →
      p ∈ (LinearMap.ker I_g'.toLinearMap)ᗮ → ‖p‖ ≤ C_K * snormC2 h) :
    (∃ (M : T →ₗ[ℝ] H),
      (∀ h : T, I_g' (M h) = I_g h.1) ∧
      (∀ h : T, ‖M h‖ ≤ C_K * snormC2 h.1)) ∧
    IsClosed (T : Set E) := by sorry

theorem ci_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    {T : Submodule ℂ E} {m : ℕ} [Module.Finite ℂ (E ⧸ T)]
    (hcodim : Module.finrank ℂ (E ⧸ T) ≤ m)
    (data : OneNoteData m T) : False := by sorry

theorem ci_focal {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]
    (hW_ne : ∃ v : W, v ≠ 0)
    (ℓ : ℝ) (s : W → ℝ)
    (hs_range : ∀ v : W, v ≠ 0 → s v ∈ Set.Ioo 0 ℓ)
    (hs_cont : ContinuousOn s {v : W | v ≠ 0})
    (hs_scale : ∀ (a : ℝ) (v : W), a ≠ 0 → v ≠ 0 → s (a • v) = s v)
    (hs_sub : ∀ s_star : ℝ, ∃ U : Submodule ℝ W, ∀ v : W, v ∈ U ↔ v = 0 ∨ s v = s_star) :
    ∃! τ : ℝ, τ ∈ Set.Ioo 0 ℓ ∧ ∀ v : W, v ≠ 0 → s v = τ := by sorry

theorem ci_pair_point_and_time {E S : Type*} [AddCommGroup E] [Module ℝ E]
    [Nonempty S] [Neg S] {n : ℕ} (hn : 3 ≤ n)
    (w : Fin (n - 1) → E) (hw : LinearIndependent ℝ w)
    (ϖ : Fin (n - 1) → ℝ) (hsymm : ∀ i j, ϖ j • w i = ϖ i • w j)
    (tauDiff : S → ℝ) (hconst : ∀ v₁ v₂, tauDiff v₁ = tauDiff v₂)
    (hodd : ∀ v, tauDiff (-v) = -tauDiff v) :
    (∀ i, ϖ i = 0) ∧ (∀ v, tauDiff v = 0) := by sorry

theorem ci_pair {n : ℕ} (ctx : SimpleMetricContext n) (O : ctx.OpenSet)
    (g g' : ctx.Metric) (hdist : ctx.sameBoundaryDist g g')
    (h_c_to_b : ctx.IsometricOver O g g' → PairAllMatched ctx O g g')
    (h_supp_K : ∀ (K : ctx.CompactIn O) (u : ctx.FunK K), ctx.scaleMetric g u ∈ ctx.SupportedIn O)
    (h_a_to_c : PairFiniteCodim ctx O g g' → ctx.IsometricOver O g g') :
    (PairFiniteCodim ctx O g g' ↔ PairAllMatched ctx O g g') ∧
    (PairAllMatched ctx O g g' ↔ ctx.IsometricOver O g g') ∧
    (O = ctx.interiorAll → (PairFiniteCodim ctx O g g' ↔ ctx.BoundaryIsometric g g')) := by sorry

theorem ci_cone_contradiction {m : ℕ}
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (hne : ∀ i, v i ≠ 0)
    (F M δ : ℕ → ℝ) (C C_int : ℝ) (hC : 0 < C) (hCint : 0 ≤ C_int)
    (hF_nn : ∀ i, 0 ≤ F i) (hM_nn : ∀ i, 0 ≤ M i)
    (hF_zero : Tendsto F atTop (𝓝 0)) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hest : ∀ᶠ i in atTop, F i ≤ C * (‖v i‖ + (M i) ^ 2) + δ i * F i)
    (hinterp : ∀ᶠ i in atTop, M i ≤ C_int * (F i) ^ ((3 : ℝ) / 4))
    (hweak_match : ∀ (η : EuclideanSpace ℝ (Fin m)) (φ : ℕ → ℕ),
      StrictMono φ → ‖η‖ = 1 →
      Tendsto (fun i => (‖v (φ i)‖)⁻¹ • v (φ i)) atTop (𝓝 η) →
      (∀ᶠ i in atTop, F (φ i) ≤ (2 * C) * ‖v (φ i)‖) → False) :
    False := by sorry

theorem ci_cover {n : ℕ} (ctx : SimpleMetricContext n) (O : ctx.OpenSet) (N : ℕ)
    (ι : Type*) [Countable ι] [Nonempty ι]
    (A₀ : ι → Set ctx.Metric)
    (r : ι → ℕ)
    (split : ∀ i, FinDimSplitting ctx.Tensor (N + r i))
    (hcontY : ∀ i, Continuous (fun p : ctx.Metric × ctx.Metric => (split i).prY (ctx.diff p.1 p.2)))
    (hcontZ : ∀ i, Continuous (fun p : ctx.Metric × ctx.Metric =>
      (split i).snorm ((split i).prZ (ctx.diff p.1 p.2))))
    (θ₀ : ∀ i, ctx.Metric → EuclideanSpace ℝ (Fin (r i)))
    (C_lip : ι → ℝ) (hC_nn : ∀ i, 0 ≤ C_lip i)
    (hlip : ∀ i, ∀ g₁ ∈ A₀ i, ∀ g₂ ∈ A₀ i,
      ‖(split i).prY (ctx.diff g₁ g₂)‖ ≤
        C_lip i * ((split i).snorm ((split i).prZ (ctx.diff g₁ g₂)) + ‖θ₀ i g₁ - θ₀ i g₂‖))
    (hcov : ExceptionalOver ctx O ⊆ ⋃ i, A₀ i) :
    CoveredByLipGraphs ctx.diff N (ExceptionalOver ctx O) := by sorry

theorem ci_conf {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : SimpleMetricContext n) (O : ctx.OpenSet)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff) (hQ₀ : F.Q₀ = ∅)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.metricSet O)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalOver ctx O)) :
    IsResidual {G : Fam | ∀ q : Q, RigidOver ctx O (F.eval G q)} := by sorry

theorem ci_confcor {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : SimpleMetricContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff) (hQ₀ : F.Q₀ = ∅)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.metricSet ctx.interiorAll)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalOver ctx ctx.interiorAll)) :
    IsResidual {G : Fam | ∀ q : Q, BoundaryRigid ctx (F.eval G q)} := by sorry

theorem thm_A {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : SimpleMetricContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff) (hQ₀ : F.Q₀ = ∅)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.metricSet ctx.interiorAll)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalOver ctx ctx.interiorAll)) :
    IsResidual {G : Fam | ∀ q : Q, BoundaryRigid ctx (F.eval G q)} := by sorry

theorem thm_A_single {n : ℕ} (ctx : SimpleMetricContext n)
    (F : FamilySpace Unit ctx.Metric ctx.Tensor ctx.Metric)
    (hdiff : F.diff = ctx.diff) (heval : ∀ g : ctx.Metric, F.eval g () = g)
    (hQ₀ : F.Q₀ = ∅)
    (hEval_in : ∀ g : ctx.Metric, g ∈ ctx.metricSet ctx.interiorAll)
    (hcov : CoveredByLipGraphs ctx.diff 1 (ExceptionalOver ctx ctx.interiorAll)) :
    IsResidual {g : ctx.Metric | BoundaryRigid ctx g} := by sorry

end GenericRigidity.PartI

namespace GenericRigidity.PartII

theorem cv_finite_contradiction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s_seq : ℕ → ℝ) (s : ℝ) (hne : ∀ i, s_seq i ≠ s) (hlim_s : Tendsto s_seq atTop (𝓝 s))
    (J_val dJ_seq : ℕ → E) (dJ : E) (hdJ_ne : dJ ≠ 0)
    (hlim_dJ : Tendsto dJ_seq atTop (𝓝 dJ))
    (hortho : ∀ i, ⟪J_val i, dJ⟫ = 0)
    (htaylor : ∃ C : ℝ, ∀ i, ‖J_val i - (s - s_seq i) • dJ_seq i‖ ≤ C * (s - s_seq i) ^ 2) :
    False := by sorry

theorem cv_reg_b {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (inp : PartI.SUOperatorInputs H Y) :
    FiniteDimensional ℝ inp.kernel := by sorry

theorem cv_reg_c {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}
    (inp : PartI.SUOperatorInputs H Y)
    (Λ : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (hΛ_inj : ∀ f ∈ inp.kernel, Λ f = 0 → f = 0) :
    ∃ (C : ℝ) (i₀ : ℕ), 0 < C ∧
      ∀ i ≥ i₀, ∀ f ∈ inp.divFreeSeq i, ‖f‖ ≤ C * (‖inp.N_seq i f‖ + ‖Λ f‖) := by sorry

theorem cv_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    {T : Submodule ℂ E} {m : ℕ} [Module.Finite ℂ (E ⧸ T)]
    (hcodim : Module.finrank ℂ (E ⧸ T) ≤ m)
    (data : PartI.OneNoteData m T) : False := by sorry

theorem cv_focal {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Vt : Submodule ℝ W) [FiniteDimensional ℝ Vt] (hVt_pos : 0 < Module.finrank ℝ Vt)
    (S_fin : Finset ℝ) (V' : ℝ → Submodule ℝ W)
    (hdim : ∀ s ∈ S_fin, FiniteDimensional ℝ (V' s) ∧ Module.finrank ℝ (V' s) = Module.finrank ℝ Vt)
    (hcover : ∀ J ∈ Vt, J ≠ 0 → ∃ s ∈ S_fin, J ∈ V' s) :
    ∃ s ∈ S_fin, Vt = V' s := by sorry

theorem cv_local_algebraic_core {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 3 ≤ n)
    (w : Fin (n - 1) → E) (hw : LinearIndependent ℝ w)
    (ϖ : Fin (n - 1) → ℝ) (hsymm : ∀ i j, ϖ j • w i = ϖ i • w j)
    (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    (hB_symm : ∀ u v, B u v = B v u)
    (dc : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hcone : ∀ v ∈ U, B v v = 2 * ‖v‖ * dc v) :
    (∀ i, ϖ i = 0) ∧ dc = 0 ∧ (∀ v, B v v = 0) := by sorry

theorem cv_global_same_time {ℓ : ℝ} (hℓ : 0 < ℓ)
    (S_set : Set ℝ) (hS_sub : S_set ⊆ Set.Icc 0 ℓ) (hS_closed : IsClosed S_set)
    (τ : ℝ → ℝ) (hτ_cont : ContinuousOn τ S_set) (hτ_surj : τ '' S_set = Set.Icc 0 ℓ)
    (hτ_deriv : ∀ s ∈ S_set,
      Tendsto (fun s' => (τ s' - τ s) / (s' - s)) (𝓝[S_set \ {s}] s) (𝓝 1)) :
    S_set = Set.Icc 0 ℓ ∧ ∀ s ∈ Set.Icc 0 ℓ, τ s = s := by sorry

theorem cv_cone_contradiction {m : ℕ}
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (hne : ∀ i, v i ≠ 0)
    (F M δ : ℕ → ℝ) (C C_int : ℝ) (hC : 0 < C) (hCint : 0 ≤ C_int)
    (hF_nn : ∀ i, 0 ≤ F i) (hM_nn : ∀ i, 0 ≤ M i)
    (hF_zero : Tendsto F atTop (𝓝 0)) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hest : ∀ᶠ i in atTop, F i ≤ C * (‖v i‖ + (M i) ^ 2) + δ i * F i)
    (hinterp : ∀ᶠ i in atTop, M i ≤ C_int * (F i) ^ ((3 : ℝ) / 4))
    (hweak_match : ∀ (η : EuclideanSpace ℝ (Fin m)) (φ : ℕ → ℕ),
      StrictMono φ → ‖η‖ = 1 →
      Tendsto (fun i => (‖v (φ i)‖)⁻¹ • v (φ i)) atTop (𝓝 η) →
      (∀ᶠ i in atTop, F (φ i) ≤ (2 * C) * ‖v (φ i)‖) → False) :
    False := by sorry

theorem cv_cover {n : ℕ} (ctx : LensMetricContext n) (N : ℕ)
    (ι : Type*) [Countable ι] [Nonempty ι]
    (A₀ : ι → Set ctx.Metric)
    (r : ι → ℕ)
    (split : ∀ i, FinDimSplitting ctx.Tensor (N + r i))
    (hcontY : ∀ i, Continuous (fun p : ctx.Metric × ctx.Metric => (split i).prY (ctx.diff p.1 p.2)))
    (hcontZ : ∀ i, Continuous (fun p : ctx.Metric × ctx.Metric =>
      (split i).snorm ((split i).prZ (ctx.diff p.1 p.2))))
    (θ₀ : ∀ i, ctx.Metric → EuclideanSpace ℝ (Fin (r i)))
    (C_lip : ι → ℝ) (hC_nn : ∀ i, 0 ≤ C_lip i)
    (hlip : ∀ i, ∀ g₁ ∈ A₀ i, ∀ g₂ ∈ A₀ i,
      ‖(split i).prY (ctx.diff g₁ g₂)‖ ≤
        C_lip i * ((split i).snorm ((split i).prZ (ctx.diff g₁ g₂)) + ‖θ₀ i g₁ - θ₀ i g₂‖))
    (hcov : ExceptionalLensMetric ctx ⊆ ⋃ i, A₀ i) :
    CoveredByLipGraphs ctx.diff N (ExceptionalLensMetric ctx) := by sorry

theorem cv_main_b {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : LensMetricContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff) (hQ₀ : F.Q₀ = ∅)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalLensMetric ctx))
    (hinv_od : IsOpen {G : Fam | ∀ q : Q, ctx.InvariantsImmersion (2 * n + k + 1) (F.eval G q)} ∧
      Dense {G : Fam | ∀ q : Q, ctx.InvariantsImmersion (2 * n + k + 1) (F.eval G q)})
    (hglobal : ∀ (g : ctx.Metric) (comp : ctx.Comparison),
      ctx.SameLensOnComplete g comp → ¬ ctx.ExceptionalPair g comp →
      ctx.InvariantsImmersion (2 * n + k + 1) g → ctx.BoundaryIsometric g comp) :
    IsResidual {G : Fam | ∀ q : Q, LensRigidComplete ctx (F.eval G q)} := by sorry

theorem cv_main_a {n : ℕ} (ctx : LensMetricContext n)
    (F : FamilySpace Unit ctx.Metric ctx.Tensor ctx.Metric)
    (hdiff : F.diff = ctx.diff) (heval : ∀ g : ctx.Metric, F.eval g () = g)
    (hQ₀ : F.Q₀ = ∅)
    (hcov : CoveredByLipGraphs ctx.diff 1 (ExceptionalLensMetric ctx))
    (hinv_od : IsOpen {g : ctx.Metric | ctx.InvariantsImmersion (2 * n + 1) g} ∧
      Dense {g : ctx.Metric | ctx.InvariantsImmersion (2 * n + 1) g})
    (hglobal : ∀ (g : ctx.Metric) (comp : ctx.Comparison),
      ctx.SameLensOnComplete g comp → ¬ ctx.ExceptionalPair g comp →
      ctx.InvariantsImmersion (2 * n + 1) g → ctx.BoundaryIsometric g comp) :
    IsResidual {g : ctx.Metric | LensRigidComplete ctx g} := by sorry

theorem thm_B {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : LensMetricContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff) (hQ₀ : F.Q₀ = ∅)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalLensMetric ctx))
    (hinv_od : IsOpen {G : Fam | ∀ q : Q, ctx.InvariantsImmersion (2 * n + k + 1) (F.eval G q)} ∧
      Dense {G : Fam | ∀ q : Q, ctx.InvariantsImmersion (2 * n + k + 1) (F.eval G q)})
    (hglobal : ∀ (g : ctx.Metric) (comp : ctx.Comparison),
      ctx.SameLensOnComplete g comp → ¬ ctx.ExceptionalPair g comp →
      ctx.InvariantsImmersion (2 * n + k + 1) g → ctx.BoundaryIsometric g comp) :
    IsResidual {G : Fam | ∀ q : Q, LensRigidRegular ctx (F.eval G q)} := by sorry

theorem cv_regular {n : ℕ} (ctx : LensMetricContext n)
    (hres : IsResidual {g : ctx.Metric | LensRigidComplete ctx g}) :
    IsResidual {g : ctx.RegularSet | LensRigidRegular ctx g.1} := by sorry

theorem cv_examples_jacobi_core
    {a η b : ℝ} (hη0 : 0 < η) (hη1 : η < Real.pi / 4)
    (hb : a + Real.sin (2 * η) / Real.cos (2 * η) < b)
    (J₁ J₁' : ℝ → ℝ)
    (hJ₁_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt J₁ (J₁' t) t)
    (hJ₁'_anti : ∀ t ∈ Set.Icc a b, (∀ s ∈ Set.Icc a t, 0 < J₁ s) → J₁' t ≤ J₁' a)
    (hJ₁a : J₁ a = Real.sin (2 * η)) (hJ₁'a : J₁' a = -Real.cos (2 * η))
    {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (J₂ J₂' q : ℝ → ℝ)
    (hq : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ q t)
    (hJ₂_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt J₂ (J₂' t) t)
    (hJ₂'_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt J₂' (q t * J₂ t) t)
    (h0_1 : J₂ t₁ = 0) (h0_2 : J₂ t₂ = 0) :
    (∃ t ∈ Set.Ioc a b, J₁ t = 0) ∧ (∀ t ∈ Set.Icc t₁ t₂, J₂ t = 0) := by sorry

end GenericRigidity.PartII

namespace GenericRigidity.PartIII

theorem cl_small {σ C' C_sub b e x int_f : ℝ}
    (hσ : 0 < σ) (hC' : 1 ≤ C') (hCsub : 1 ≤ C_sub)
    (he : 0 < e) (hbe : e ≤ b) (hx_nn : 0 ≤ x)
    (hsub_pos : 0 ≤ int_f + e) (hsub_neg : 0 ≤ -int_f + e)
    (hx_sq : x ^ 2 ≤ 2 * C_sub * b * e)
    (corr : ℝ → ℝ) (hcorr_int : Integrable corr volume)
    (hcorr_bdd1 : ∀ t, |corr t| ≤ 2 * x ^ 2)
    (hcorr_bdd2 : ∀ t, |corr t| ≤ C' * b ^ 2 * Real.exp (-σ * |t|)) :
    |int_f| ≤ e ∧
    |∫ t : ℝ, corr t| ≤
      (4 * C_sub * (4 / σ * (1 + Real.log (2 * C' * C_sub)) + 2 / σ)) *
        b * e * (1 + Real.log (b / e)) := by sorry

theorem cl_closed {E H W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
    (L : E →L[ℝ] W) (L' : H →L[ℝ] W)
    (C : ℝ) (hC_nn : 0 ≤ C)
    (T : Submodule ℝ E) (hT : ∀ h : E, h ∈ T ↔ ∃ p : H, L' p = L h)
    (hcoer_orth : ∀ h : E, ∀ p : H, L' p = L h →
      p ∈ (LinearMap.ker L'.toLinearMap)ᗮ → ‖p‖ ≤ C * ‖h‖) :
    (∃ (M : T →ₗ[ℝ] H),
      (∀ h : T, L' (M h) = L h.1) ∧
      (∀ h : T, ‖M h‖ ≤ C * ‖h.1‖)) ∧
    IsClosed (T : Set E) := by sorry

theorem cl_zero_contradiction {E : Type*} [AddCommGroup E] [Module ℂ E]
    {U : Submodule ℂ E} {m : ℕ} [Module.Finite ℂ (E ⧸ U)]
    (hcodim : Module.finrank ℂ (E ⧸ U) ≤ m)
    (u : Fin (m + 1) → E)
    (hwf_contradict : ∀ (a : Fin (m + 1) → ℂ) (j : Fin (m + 1)),
      a j ≠ 0 → (∑ i, a i • u i) ∈ U → False) :
    False := by sorry

theorem cl_focal {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]
    (hW_ne : ∃ v : W, v ≠ 0)
    (s : W → ℝ)
    (hs_cont : ContinuousOn s {v : W | v ≠ 0})
    (hs_scale : ∀ (a : ℝ) (v : W), a ≠ 0 → v ≠ 0 → s (a • v) = s v)
    (hs_sub : ∀ s_star : ℝ, ∃ U : Submodule ℝ W, ∀ v : W, v ∈ U ↔ v = 0 ∨ s v = s_star) :
    ∃! c : ℝ, ∀ v : W, v ≠ 0 → s v = c := by sorry

theorem cl_points_and_time {E S : Type*} [AddCommGroup E] [Module ℝ E]
    [Nonempty S] [Neg S] {n : ℕ} (hn : 3 ≤ n)
    (J' : Fin (n - 1) → E) (hJ' : LinearIndependent ℝ J')
    (ϖ : Fin (n - 1) → ℝ) (hsymm : ∀ i j, ϖ j • J' i = ϖ i • J' j)
    (c : S → ℝ) (hconst : ∀ v₁ v₂, c v₁ = c v₂) (hodd : ∀ v, c (-v) = -c v) :
    (∀ i, ϖ i = 0) ∧ (∀ v, c v = 0) := by sorry

theorem cl_pair {n : ℕ} (ctx : AnosovContext n) (O : ctx.OpenSet)
    (g : ctx.Metric) (p : ctx.Partner g)
    (h_c_to_b : ctx.IsometricImmersionWithConj O g p → PairAllMatched ctx O g p)
    (h_supp_K : ∀ (K : ctx.CompactIn O) (u : ctx.FunK K), ctx.scaleMetric g u ∈ ctx.SupportedIn O)
    (h_a_to_c : PairFiniteCodim ctx O g p → ctx.IsometricImmersionWithConj O g p) :
    (PairFiniteCodim ctx O g p ↔ PairAllMatched ctx O g p) ∧
    (PairAllMatched ctx O g p ↔ ctx.IsometricImmersionWithConj O g p) ∧
    (O = ctx.wholeManifold → (PairFiniteCodim ctx O g p ↔ ctx.MarkedIsometric g p)) := by sorry

theorem cl_slice {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {r : ℕ}
    (G_img K_g' K_orth D_c : Submodule ℝ H)
    [FiniteDimensional ℝ K_g']
    (R : H →L[ℝ] H)
    (hR_Dc : ∀ k ∈ D_c, R k = k)
    (hR_G : ∀ g ∈ G_img, R g = 0)
    (hR_ker_sub : ∀ k, R k = 0 → k ∈ G_img)
    (hdisj : Disjoint G_img K_g')
    (q : H → ℝ) (hq_nn : ∀ k, 0 ≤ q k)
    (hq_inv : ∀ (g κ k₁ : H), g ∈ G_img → κ ∈ K_g' → q (g + κ + k₁) = q k₁)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcoer : ∀ k₁ ∈ K_orth, ‖k₁‖ ≤ C₀ * q k₁)
    (Λ : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (hΛ_inj : ∀ k ∈ K_g'.map R.toLinearMap, Λ k = 0 → k = 0) :
    Module.finrank ℝ (K_g'.map R.toLinearMap) = Module.finrank ℝ K_g' ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (k g κ k₁ : H),
      k ∈ D_c → g ∈ G_img → κ ∈ K_g' → k₁ ∈ K_orth → k = g + κ + k₁ →
      ‖k‖ ≤ C * (q k + ‖Λ k‖) := by sorry

theorem cl_cone_contradiction {m : ℕ}
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (hne : ∀ i, v i ≠ 0)
    (ρ n_norm : ℕ → ℝ) (C₁ C₂ θ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 25)
    (hρ_nn : ∀ i, 0 ≤ ρ i) (hn_nn : ∀ i, 0 ≤ n_norm i)
    (hρ_zero : Tendsto ρ atTop (𝓝 0))
    (hslice : ∀ᶠ i in atTop, ‖v i‖ ^ ((7 : ℝ) / 8) < ρ i → n_norm i ≤ C₁ * (ρ i) ^ ((25 : ℝ) / 24))
    (hinterp : ∀ᶠ i in atTop, ρ i ≤ C₂ * (n_norm i) ^ (1 - θ))
    (hweak_match : ∀ (h : EuclideanSpace ℝ (Fin m)) (φ : ℕ → ℕ),
      StrictMono φ → ‖h‖ = 1 →
      Tendsto (fun i => (‖v (φ i)‖)⁻¹ • v (φ i)) atTop (𝓝 h) →
      (∀ᶠ i in atTop, ρ (φ i) ≤ ‖v (φ i)‖ ^ ((7 : ℝ) / 8)) → False) :
    False := by sorry

theorem cl_cover {n : ℕ} (ctx : AnosovContext n) (O : ctx.OpenSet) (N : ℕ)
    (ι : Type*) [Countable ι] [Nonempty ι]
    (A₀ : ι → Set ctx.Metric)
    (r : ι → ℕ)
    (split : ∀ i, FinDimSplitting ctx.Tensor (N + r i))
    (hcontY : ∀ i, Continuous (fun p : ctx.Metric × ctx.Metric => (split i).prY (ctx.diff p.1 p.2)))
    (hcontZ : ∀ i, Continuous (fun p : ctx.Metric × ctx.Metric =>
      (split i).snorm ((split i).prZ (ctx.diff p.1 p.2))))
    (θ₀ : ∀ i, ctx.Metric → EuclideanSpace ℝ (Fin (r i)))
    (C_lip : ι → ℝ) (hC_nn : ∀ i, 0 ≤ C_lip i)
    (hlip : ∀ i, ∀ g₁ ∈ A₀ i, ∀ g₂ ∈ A₀ i,
      ‖(split i).prY (ctx.diff g₁ g₂)‖ ≤
        C_lip i * ((split i).snorm ((split i).prZ (ctx.diff g₁ g₂)) + ‖θ₀ i g₁ - θ₀ i g₂‖))
    (hcov : NonRigidOver ctx O ⊆ ⋃ i, A₀ i) :
    CoveredByLipGraphs ctx.diff N (NonRigidOver ctx O) := by sorry

theorem cl_conf {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : AnosovContext n) (O : ctx.OpenSet)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.metricSet O)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (NonRigidOver ctx O)) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → RigidOver ctx O (F.eval G q)} := by sorry

theorem cl_fam {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : AnosovContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.metricSet ctx.wholeManifold)
    (hwhole_marked : ∀ g, RigidOver ctx ctx.wholeManifold g → MarkedRigid ctx g)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (NonRigidOver ctx ctx.wholeManifold)) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → MarkedRigid ctx (F.eval G q)} := by sorry

theorem thm_C {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : AnosovContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff) (hQ₀ : F.Q₀ = ∅)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.metricSet ctx.wholeManifold)
    (hwhole_marked : ∀ g, RigidOver ctx ctx.wholeManifold g → MarkedRigid ctx g)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (NonRigidOver ctx ctx.wholeManifold)) :
    IsResidual {G : Fam | ∀ q : Q, MarkedRigid ctx (F.eval G q)} := by sorry

end GenericRigidity.PartIII

namespace GenericRigidity.PartIV

theorem co_partners {n : ℕ} (ctx : ConnectionContext n) (cl : CekicLefeuvreLivsicInput ctx) :
    (∀ conn₁ conn₂, ctx.SamePrimitiveTraces conn₁ conn₂ → ctx.HasPartner .holonomy conn₁ conn₂) ∧
    (ctx.SimpleLengthSpectrum → ∀ conn₁ conn₂, ctx.SameLaplacianSpectrum conn₁ conn₂ →
      ctx.HasPartner .spectrum conn₁ conn₂) := by sorry

theorem co_linear_contradiction {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : Submodule ℝ E} {m : ℕ} [Module.Finite ℝ (E ⧸ T)]
    (hcodim : Module.finrank ℝ (E ⧸ T) ≤ m)
    (testForm : ℝ → Fin (m + 1) → E)
    (c' C C_S : ℝ) (hc' : 0 < c')
    (hest : ∀ (lam : ℝ), 1 ≤ lam →
      ∀ (coeff : Fin (m + 1) → ℝ), (∃ j, ‖coeff j‖ = 1) → (∀ j, ‖coeff j‖ ≤ 1) →
        (∑ j, coeff j • testForm lam j) ∈ T →
        c' / (4 * lam) - C / lam ^ 2 ≤ C_S / lam ^ 3) :
    False := by sorry

theorem co_const_sphere {n : ℕ} (hn : 3 ≤ n) {α : Type*}
    (f : EuclideanSpace ℝ (Fin n) → α)
    (hconst_eq : ∀ (ξ : EuclideanSpace ℝ (Fin n)), ξ ≠ 0 →
      ∀ v₁ v₂, ‖v₁‖ = 1 → ‖v₂‖ = 1 → ⟪ξ, v₁⟫ = 0 → ⟪ξ, v₂⟫ = 0 → f v₁ = f v₂) :
    ∀ v₁ v₂, ‖v₁‖ = 1 → ‖v₂‖ = 1 → f v₁ = f v₂ := by sorry

theorem co_pair_unitary_descent {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    {r : ℕ} (hr : 1 ≤ r)
    (p₁ : S → Matrix (Fin r) (Fin r) ℂ)
    (hp_cont : Continuous p₁)
    (hp_unit : ∀ v : S, p₁ v * (p₁ v)ᴴ = 1 ∧ (p₁ v)ᴴ * p₁ v = 1)
    (hconj_const : ∀ (B : Matrix (Fin r) (Fin r) ℂ), Bᴴ = -B →
      ∀ v v' : S, (p₁ v)ᴴ * B * p₁ v = (p₁ v')ᴴ * B * p₁ v')
    (hdet_const : ∀ v v' : S, (p₁ v).det = (p₁ v').det) :
    ∀ v v' : S, p₁ v = p₁ v' := by sorry

theorem co_slice_coercivity {H L : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {r : ℕ}
    (D_c : Submodule ℝ H) (hDc_closed : IsClosed (D_c : Set H))
    (j : H →L[ℝ] L) (hj_comp : IsCompactOperator j)
    (b_norm : H → ℝ) (hb_nn : ∀ k, 0 ≤ b_norm k)
    (hb_hom : ∀ (a : ℝ) (k : H), 0 ≤ a → b_norm (a • k) = a * b_norm k)
    (hb_sub : ∀ x y, b_norm (x - y) ≤ b_norm x + b_norm y)
    (hb_cont : Continuous b_norm)
    (C_G : ℝ) (hCG : 0 < C_G)
    (hgarding : ∀ k ∈ D_c, ‖k‖ ≤ C_G * (b_norm k + ‖j k‖))
    (Λ : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (hΛ_inj : ∀ k ∈ D_c, b_norm k = 0 → Λ k = 0 → k = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ D_c, ‖k‖ ≤ C * (b_norm k + ‖Λ k‖) := by sorry

theorem co_cone_contradiction {m : ℕ}
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (hne : ∀ i, v i ≠ 0)
    (ρ n_norm : ℕ → ℝ) (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hρ_nn : ∀ i, 0 ≤ ρ i) (hn_nn : ∀ i, 0 ≤ n_norm i)
    (hρ_zero : Tendsto ρ atTop (𝓝 0))
    (hslice : ∀ᶠ i in atTop, n_norm i ≤ C₁ * (‖v i‖ + (ρ i) ^ 2))
    (hinterp : ∀ᶠ i in atTop, ρ i ≤ C₂ * (n_norm i) ^ ((7 : ℝ) / 8))
    (hweak_match : ∀ (A : EuclideanSpace ℝ (Fin m)) (φ : ℕ → ℕ),
      StrictMono φ → ‖A‖ = 1 →
      Tendsto (fun i => (‖v (φ i)‖)⁻¹ • v (φ i)) atTop (𝓝 A) →
      (∀ᶠ i in atTop, ρ (φ i) ≤ ‖v (φ i)‖ ^ ((3 : ℝ) / 4)) → False) :
    False := by sorry

theorem co_cover {n : ℕ} (ctx : ConnectionContext n) (c : ConnectionCase) (O : ctx.OpenSet) (N : ℕ)
    (ι : Type*) [Countable ι] [Nonempty ι]
    (A₀ : ι → Set ctx.Conn)
    (r : ι → ℕ)
    (split : ∀ i, FinDimSplitting ctx.Form (N + r i))
    (hcontY : ∀ i, Continuous (fun p : ctx.Conn × ctx.Conn => (split i).prY (ctx.diff p.1 p.2)))
    (hcontZ : ∀ i, Continuous (fun p : ctx.Conn × ctx.Conn =>
      (split i).snorm ((split i).prZ (ctx.diff p.1 p.2))))
    (θ₀ : ∀ i, ctx.Conn → EuclideanSpace ℝ (Fin (r i)))
    (C_lip : ι → ℝ) (hC_nn : ∀ i, 0 ≤ C_lip i)
    (hlip : ∀ i, ∀ g₁ ∈ A₀ i, ∀ g₂ ∈ A₀ i,
      ‖(split i).prY (ctx.diff g₁ g₂)‖ ≤
        C_lip i * ((split i).snorm ((split i).prZ (ctx.diff g₁ g₂)) + ‖θ₀ i g₁ - θ₀ i g₂‖))
    (hcov : ExceptionalConn ctx c O ⊆ ⋃ i, A₀ i) :
    CoveredByLipGraphs ctx.diff N (ExceptionalConn ctx c O) := by sorry

theorem co_local_trace {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : ConnectionContext n) (O : ctx.OpenSet)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Conn ctx.Form Fam)
    (hdiff : F.diff = ctx.diff)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.connSet O)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalConn ctx .holonomy O)) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → TraceRigidOver ctx O (F.eval G q)} := by sorry

theorem co_local_spec {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : ConnectionContext n) (O : ctx.OpenSet)
    (_hsimple : ctx.SimpleLengthSpectrum)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Conn ctx.Form Fam)
    (hdiff : F.diff = ctx.diff)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.connSet O)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalConn ctx .spectrum O)) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → SpecRigidOver ctx O (F.eval G q)} := by sorry

theorem co_trace {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : ConnectionContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Conn ctx.Form Fam)
    (hdiff : F.diff = ctx.diff)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.connSet ctx.wholeManifold)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalConn ctx .holonomy ctx.wholeManifold)) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → TraceRigidOver ctx ctx.wholeManifold (F.eval G q)} := by sorry

theorem co_spec {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : ConnectionContext n) (hsimple : ctx.SimpleLengthSpectrum)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Conn ctx.Form Fam)
    (hdiff : F.diff = ctx.diff)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.connSet ctx.wholeManifold)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalConn ctx .spectrum ctx.wholeManifold)) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → SpecRigidOver ctx ctx.wholeManifold (F.eval G q)} := by sorry

theorem thm_D {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : ConnectionContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Conn ctx.Form Fam)
    (hdiff : F.diff = ctx.diff) (hQ₀ : F.Q₀ = ∅)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.connSet ctx.wholeManifold)
    (hcov_h : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalConn ctx .holonomy ctx.wholeManifold))
    (hcov_s : ctx.SimpleLengthSpectrum →
      CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalConn ctx .spectrum ctx.wholeManifold)) :
    IsResidual {G : Fam | ∀ q : Q,
      TraceRigidOver ctx ctx.wholeManifold (F.eval G q) ∧
      (ctx.SimpleLengthSpectrum → SpecRigidOver ctx ctx.wholeManifold (F.eval G q))} := by sorry

end GenericRigidity.PartIV
