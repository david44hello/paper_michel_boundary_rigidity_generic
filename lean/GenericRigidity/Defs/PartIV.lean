-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GenericRigidity.Defs.Core
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Part IV Definitions: Unitary Connections, Holonomy Traces, and Spectrum (`thm:D`, `co:*`)

Defines the abstract geometric context and cited Livšic input for Part IV of the paper
(Sections 15–18):
- Closed connected Anosov manifold `(M, g)` of dimension `n ≥ 3`
- Hermitian vector bundle `E` of arbitrary rank `rk`, unitary connections `A(E)`
  as an affine space over `Ω(E) = C^∞(M; T* M ⊗ u(E))`
- Primitive closed geodesic holonomy traces `Tr Hol_∇(γ)` (case `(h)`)
- Simple length spectrum + connection Laplacian spectrum `spec(∇* ∇)` with multiplicities,
  up to gauge equivalence or complex conjugate `(Ē, ∇̄)` (case `(s)`)
- Local gauge equivalence over nonempty open `O ⊆ M`
- Theorem `co:liv` (16.1, Cekić–Lefeuvre 2025 Theorem 1.3) explicitly typed as a cited input
-/

@[expose] public section

noncomputable section

open scoped Topology
open Set Filter

namespace GenericRigidity.PartIV

/-- The two cases treated jointly in Part IV:
- `holonomy` (`case (h)`): `Ê = E`, equal traces on primitive closed geodesics
- `spectrum` (`case (s)`): `Ê = E ⊕ Ē`, simple length spectrum and equal connection Laplacian spectrum. -/
inductive ConnectionCase
  | holonomy
  | spectrum
  deriving DecidableEq

/-- Geometric ambient context for Part IV (Unitary connections on Hermitian vector bundles
over a fixed closed connected Anosov `n`-manifold `(M, g)` with `n ≥ 3`). -/
structure ConnectionContext (n : ℕ) where
  hn : 3 ≤ n
  /-- Whether the length spectrum of `(M, g)` is simple (multiples included, distinct lengths
  unless differing only by starting point and orientation). -/
  SimpleLengthSpectrum : Prop
  /-- Space `A(E)` of smooth unitary connections on the fixed Hermitian bundle `E`. -/
  Conn : Type
  [topConn : MetricSpace Conn]
  [sepConn : TopologicalSpace.SeparableSpace Conn]
  /-- Tangent space `Ω(E) = C^∞(M; T* M ⊗ u(E))`. -/
  Form : Type
  [addForm : AddCommGroup Form]
  [modForm : Module ℝ Form]
  [topForm : TopologicalSpace Form]
  diff : Conn → Conn → Form
  /-- Arbitrary comparison Hermitian bundle with unitary connection `(E', ∇')`. -/
  OtherConn : Type
  /-- Nonempty open subsets `O ⊆ M`, with `wholeManifold` representing `O = M`. -/
  OpenSet : Type
  wholeManifold : OpenSet
  /-- Compact subsets `K ⊆ O` and forms supported in `K`. -/
  CompactIn : OpenSet → Type
  FormK : ∀ {O : OpenSet}, CompactIn O → Type
  [addFormK : ∀ {O} (K : CompactIn O), AddCommGroup (FormK K)]
  [modFormK : ∀ {O} (K : CompactIn O), Module ℝ (FormK K)]
  inclK : ∀ {O} {K : CompactIn O}, FormK K →ₗ[ℝ] Form
  /-- Holonomy trace equality on all primitive closed geodesics (`co:tr`). -/
  SamePrimitiveTraces : Conn → OtherConn → Prop
  /-- Equality of the spectra of `∇* ∇` and `∇'* ∇'` with multiplicities. -/
  SameLaplacianSpectrum : Conn → OtherConn → Prop
  /-- Gauge equivalence `(E', ∇') ≃ (E, ∇)` over `O`. -/
  GaugeEquivOver : OpenSet → Conn → OtherConn → Prop
  /-- Gauge equivalence `(E', ∇') ≃ (Ē, ∇̄)` (complex conjugate bundle) over `O`. -/
  ConjGaugeEquivOver : OpenSet → Conn → OtherConn → Prop
  /-- Existence of a smooth parallel unitary section `p : π* Ê' → π* Ê` over `SM` (`co:par`). -/
  HasPartner : ConnectionCase → Conn → OtherConn → Prop
  /-- Matched perturbations `T(∇₁, ∇₂, p)` for a partner (`co:match`). -/
  Matched : ConnectionCase → Conn → OtherConn → Submodule ℝ Form
  /-- Local affine space `C = ∇₀ + D` of connections agreeing with `∇₀` outside `O`. -/
  connSet : OpenSet → Set Conn

attribute [instance] ConnectionContext.topConn ConnectionContext.sepConn
  ConnectionContext.addForm ConnectionContext.modForm ConnectionContext.topForm
  ConnectionContext.addFormK ConnectionContext.modFormK

/-- **Theorem `co:liv` (16.1) — CITED INPUT (Ceki\'c and Lefeuvre [CL1, Theorem 1.3]):**
Equal traces of holonomies along all primitive closed geodesics yield a smooth section `p`
of unitary maps `π* F₂ → π* F₁` parallel along the geodesic flow.
(Passed as an explicit typed hypothesis, with no custom Lean postulates.) -/
structure CekicLefeuvreLivsicInput {n : ℕ} (ctx : ConnectionContext n) where
  /-- Case (h): equal holonomy traces on primitive closed geodesics give a partner `p` for `E`. -/
  livsic_holonomy : ∀ (conn₁ : ctx.Conn) (conn₂ : ctx.OtherConn),
    ctx.SamePrimitiveTraces conn₁ conn₂ → ctx.HasPartner .holonomy conn₁ conn₂
  /-- Case (s) via Duistermaat–Guillemin [DG] + [CL1 Thm 1.3]: under simple length spectrum,
  equal connection Laplacian spectra determine `2 Re Tr Hol(γ) = Tr Hol_{∇⊕∇̄}(γ)` on all
  primitive closed geodesics, hence yield a partner `p` for `Ê = E ⊕ Ē`. -/
  duistermaat_guillemin_and_livsic :
    ctx.SimpleLengthSpectrum →
    ∀ (conn₁ : ctx.Conn) (conn₂ : ctx.OtherConn),
      ctx.SameLaplacianSpectrum conn₁ conn₂ → ctx.HasPartner .spectrum conn₁ conn₂

/-- Trace rigidity of `conn` over `O` (Theorem `co:local` case (h), and `co:trace` / `thm:D(a)` when `O = M`). -/
def TraceRigidOver {n : ℕ} (ctx : ConnectionContext n) (O : ctx.OpenSet) (conn : ctx.Conn) : Prop :=
  ∀ conn' : ctx.OtherConn, ctx.SamePrimitiveTraces conn conn' → ctx.GaugeEquivOver O conn conn'

/-- Spectral rigidity of `conn` over `O` up to complex conjugation
(Theorem `co:local` case (s), and `co:spec` / `thm:D(b)` when `O = M`). -/
def SpecRigidOver {n : ℕ} (ctx : ConnectionContext n) (O : ctx.OpenSet) (conn : ctx.Conn) : Prop :=
  ∀ conn' : ctx.OtherConn, ctx.SameLaplacianSpectrum conn conn' →
    ctx.GaugeEquivOver O conn conn' ∨ ctx.ConjGaugeEquivOver O conn conn'

/-- Exceptional connections in `C` for case `c` over `O`. -/
def ExceptionalConn {n : ℕ} (ctx : ConnectionContext n) (c : ConnectionCase) (O : ctx.OpenSet) :
    Set ctx.Conn :=
  match c with
  | .holonomy => {conn ∈ ctx.connSet O | ¬ TraceRigidOver ctx O conn}
  | .spectrum => {conn ∈ ctx.connSet O | ¬ SpecRigidOver ctx O conn}

/-- Finite-codimension assumption of Theorem `co:pair` (16.3). -/
def PairFiniteCodim {n : ℕ} (ctx : ConnectionContext n) (c : ConnectionCase) (O : ctx.OpenSet)
    (conn : ctx.Conn) (conn' : ctx.OtherConn) : Prop :=
  letI := ctx.addForm
  letI := ctx.modForm
  ∀ K : ctx.CompactIn O,
    letI := ctx.addFormK K
    letI := ctx.modFormK K
    HasFiniteCodim ((ctx.Matched c conn conn').comap (ctx.inclK (K := K)))

end GenericRigidity.PartIV
