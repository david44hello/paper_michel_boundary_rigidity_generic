-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GenericRigidity.Defs.Core
public import GenericRigidity.Defs.PartI
public import GenericRigidity.Defs.PartII
public import GenericRigidity.Defs.Witnesses
public import GenericRigidity.Parts.PartI
public import GenericRigidity.Engines.GenericAvoidance
public import GenericRigidity.Engines.CountableCover
public import GenericRigidity.Engines.ConeBootstrap
public import GenericRigidity.Engines.OperatorStability
public import GenericRigidity.Engines.FocalAndAlgebra

/-!
# Part II: Lens Data and Regular Metrics (Sections 6–10)

Formalizes the abstract topological, functional-analytic, measure-theoretic, ODE, and
algebraic arguments of Part II of the paper (Theorem B, Theorems 6.1, 10.1, Corollary 6.2,
Lemmas 7.2, 7.4(b)–(c), 7.5, 9.1, 9.2, 9.3, Propositions 6.3, 8.1, 9.4, 10.2). What is
proved is each Lean statement below with its explicit hypotheses.
-/

@[expose] public section

noncomputable section

open scoped Topology RealInnerProductSpace
open Set Filter MeasureTheory

namespace GenericRigidity.PartII

/-! ### Lemma `cv:finite` (7.2): Finiteness of Lagrangian intersections `L ∩ V'_s(z) ≠ 0` -/

/-- **Lemma `cv:finite` (7.2):** Let `L` be a Lagrangian subspace of `T_z D` (`ω|_L = 0`).
If a sequence of distinct times `s_i → s` in `[0, ℓ]` had unit vectors `J_i ∈ L ∩ V'_{s_i}(z)`
converging to a unit vector `J ∈ L ∩ V'_s(z)`, then `ω(J_i, J) = 0` together with the Taylor
expansion `J_i(s) = (s - s_i) • ∇_t J_i(s_i) + O((s - s_i)²)` yields `‖∇_t J(s)‖² = 0`,
contradicting `∇_t J(s) ≠ 0` (since `J ≠ 0` and `J(s) = 0`). -/
theorem cv_finite_contradiction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s_seq : ℕ → ℝ) (s : ℝ) (hne : ∀ i, s_seq i ≠ s) (hlim_s : Tendsto s_seq atTop (𝓝 s))
    (J_val dJ_seq : ℕ → E) (dJ : E) (hdJ_ne : dJ ≠ 0)
    (hlim_dJ : Tendsto dJ_seq atTop (𝓝 dJ))
    (hortho : ∀ i, ⟪J_val i, dJ⟫ = 0)
    (htaylor : ∃ C : ℝ, ∀ i, ‖J_val i - (s - s_seq i) • dJ_seq i‖ ≤ C * (s - s_seq i) ^ 2) :
    False := by
  rcases htaylor with ⟨C, hC⟩
  -- Divide J_val i by (s - s_seq i) ≠ 0: the quotient tends to dJ, yet is orthogonal to dJ!
  have hq_lim : Tendsto (fun i => (s - s_seq i)⁻¹ • J_val i) atTop (𝓝 dJ) := by
    have hdiff_zero : Tendsto (fun i => (s - s_seq i)⁻¹ • J_val i - dJ_seq i) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun i => C * |s - s_seq i|) (fun _ => norm_nonneg _) (fun i => ?_) ?_
      · have hne0 : s - s_seq i ≠ 0 := sub_ne_zero.mpr (hne i).symm
        have heq : (s - s_seq i)⁻¹ • J_val i - dJ_seq i =
            (s - s_seq i)⁻¹ • (J_val i - (s - s_seq i) • dJ_seq i) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hne0, one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_inv]
        calc |s - s_seq i|⁻¹ * ‖J_val i - (s - s_seq i) • dJ_seq i‖
            ≤ |s - s_seq i|⁻¹ * (C * (s - s_seq i) ^ 2) :=
              mul_le_mul_of_nonneg_left (hC i) (inv_nonneg.mpr (abs_nonneg _))
          _ = C * |s - s_seq i| := by
              have hsq : (s - s_seq i) ^ 2 = |s - s_seq i| ^ 2 := (sq_abs _).symm
              rw [hsq]
              have habs : |s - s_seq i| ≠ 0 := abs_ne_zero.mpr hne0
              field_simp
      · have hsub : Tendsto (fun i => |s - s_seq i|) atTop (𝓝 0) := by
          have h1 := ((tendsto_const_nhds (x := s)).sub hlim_s).abs
          simpa only [sub_self, abs_zero] using h1
        simpa only [mul_zero] using hsub.const_mul C
    have hadd := hdiff_zero.add hlim_dJ
    simpa only [zero_add, sub_add_cancel] using hadd
  have hinner_lim : Tendsto (fun i => ⟪(s - s_seq i)⁻¹ • J_val i, dJ⟫) atTop (𝓝 ⟪dJ, dJ⟫) :=
    hq_lim.inner (tendsto_const_nhds (x := dJ))
  have hinner_zero : ∀ i, ⟪(s - s_seq i)⁻¹ • J_val i, dJ⟫ = 0 := fun i => by
    rw [real_inner_smul_left, hortho i, mul_zero]
  have hdJ0 : ⟪dJ, dJ⟫ = 0 :=
    tendsto_nhds_unique hinner_lim (by simp [hinner_zero])
  have hnorm0 : ‖dJ‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]; exact hdJ0
  exact hdJ_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-! ### Lemmas `cv:reg` (7.4), `cv:bound` (7.5), and Proposition `cv:zero` (8.1) -/

/-- **Lemma `cv:reg` (7.4(b)):** Finite-dimensionality of `K' = {h ∈ L²(M') : δ_{g'} h = 0, a I_{g'} h = 0}`. -/
theorem cv_reg_b {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (inp : PartI.SUOperatorInputs H Y) :
    FiniteDimensional ℝ inp.kernel :=
  PartI.ci_reg_b inp

/-- **Lemma `cv:reg` (7.4(c)):** Uniform stability estimate for weighted normal operator `N_{G_i}`. -/
theorem cv_reg_c {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}
    (inp : PartI.SUOperatorInputs H Y)
    (Λ : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (hΛ_inj : ∀ f ∈ inp.kernel, Λ f = 0 → f = 0) :
    ∃ (C : ℝ) (i₀ : ℕ), 0 < C ∧
      ∀ i ≥ i₀, ∀ f ∈ inp.divFreeSeq i, ‖f‖ ≤ C * (‖inp.N_seq i f‖ + ‖Λ f‖) :=
  PartI.ci_reg_c inp Λ hΛ_inj

/-- **Proposition `cv:zero` (8.1):** One-note test for lens data: if `(g, g')` is exceptional
(`B ≠ ∅`), then `{u ∈ C_K^∞ : u g ∈ T}` cannot have finite codimension `≤ m`. -/
theorem cv_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    {T : Submodule ℂ E} {m : ℕ} [Module.Finite ℂ (E ⧸ T)]
    (hcodim : Module.finrank ℂ (E ⧸ T) ≤ m)
    (data : PartI.OneNoteData m T) : False :=
  PartI.ci_zero hcodim data

/-! ### Lemma `cv:focal` (9.1): Non-exceptional pair yields `V_t(z) = V'_s(z)` -/

/-- **Lemma `cv:focal` (9.1):** If every nonzero `J ∈ V_t(z)` lies in `V'_s(z)` for one of
finitely many times `s ∈ S_fin` (by `cv:finite`), and `dim V_t(z) = dim V'_s(z)` for all `s`,
then `V_t(z) = V'_s(z)` for some `s ∈ S_fin`.
(Proved unconditionally via `not_biUnion_proper_submodules_real`!) -/
theorem cv_focal {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Vt : Submodule ℝ W) [FiniteDimensional ℝ Vt] (hVt_pos : 0 < Module.finrank ℝ Vt)
    (S_fin : Finset ℝ) (V' : ℝ → Submodule ℝ W)
    (hdim : ∀ s ∈ S_fin, FiniteDimensional ℝ (V' s) ∧ Module.finrank ℝ (V' s) = Module.finrank ℝ Vt)
    (hcover : ∀ J ∈ Vt, J ≠ 0 → ∃ s ∈ S_fin, J ∈ V' s) :
    ∃ s ∈ S_fin, Vt = V' s := by
  let U : ℝ → Submodule ℝ Vt := fun s => (V' s).comap Vt.subtype
  by_cases hall : ∃ s ∈ S_fin, U s = ⊤
  · rcases hall with ⟨s, hs, htop⟩
    have hle : Vt ≤ V' s := by
      intro x hx
      have : (⟨x, hx⟩ : Vt) ∈ U s := by rw [htop]; trivial
      exact this
    have : FiniteDimensional ℝ (V' s) := (hdim s hs).1
    exact ⟨s, hs, Submodule.eq_of_le_of_finrank_eq hle (hdim s hs).2.symm⟩
  · push Not at hall
    rcases not_biUnion_proper_submodules_real S_fin U hall with ⟨⟨v, hvVt⟩, hv_not⟩
    by_cases hv0 : v = 0
    · -- Since 0 ∈ U s for all s ∈ S_fin, S_fin must be empty; yet Vt ≠ ⊥ gives J ≠ 0, contradicting hcover!
      have hVt_ne : Vt ≠ ⊥ := fun h => by rw [h, finrank_bot] at hVt_pos; omega
      obtain ⟨J, hJVt, hJne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVt_ne
      rcases hcover J hJVt hJne with ⟨s, hs, _⟩
      exact (hv_not s hs (by simp [U, hv0])).elim
    · rcases hcover v hvVt hv0 with ⟨s, hs, hvs⟩
      exact (hv_not s hs hvs).elim

/-! ### Lemma `cv:local` (9.2): Local isometries via `ϖ = 0` and quadratic-cone irreducibility -/

/-- **Lemma `cv:local` (9.2) — Algebraic Core:**
In dimension `n ≥ 3`:
1. `ϖ_j • w_i = ϖ_i • w_j` with linearly independent `w : Fin (n - 1) → E` implies `ϖ = 0`
   (so `F(v) = Θ(x)` is constant on the open ball in `S_x M`, and `s - t = c(x)`).
2. `q(w) = |dΘ(w)|²_{g'} - |w|²_g - (dc(w))² = 2 |w|_g dc(w)` on a nonempty open cone `U ⊆ ℝ^n`
   implies `dc = 0` and `q = 0` (so `Θ` is a local isometry and `dΘ(v) = e(v)`). -/
theorem cv_local_algebraic_core {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 3 ≤ n)
    (w : Fin (n - 1) → E) (hw : LinearIndependent ℝ w)
    (ϖ : Fin (n - 1) → ℝ) (hsymm : ∀ i j, ϖ j • w i = ϖ i • w j)
    (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    (hB_symm : ∀ u v, B u v = B v u)
    (dc : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hcone : ∀ v ∈ U, B v v = 2 * ‖v‖ * dc v) :
    (∀ i, ϖ i = 0) ∧ dc = 0 ∧ (∀ v, B v v = 0) :=
  ⟨varpi_eq_zero_of_symm_linIndep (by omega) w hw ϖ hsymm,
   quadratic_cone_irreducibility hn B hB_symm dc U hU_open hU_ne hcone⟩

/-! ### Proposition `cv:global` (9.4): Global boundary-fixing isometry from scalar invariants -/

/-- **Proposition `cv:global` (9.4), Step 2 (Exact Measure-One / Derivative-One Core):**
Along every geodesic `γ_z`, `z ∈ D`, the closed set `Σ ⊆ [0, ℓ(z)]` of times `s` admitting
a partner `τ(s) ∈ [0, ℓ(z)]` with `F̂_{g'}(γ̇'_z(s)) = F̂_g(γ̇_z(τ(s)))` satisfies `Σ = [0, ℓ(z)]`
and `τ(s) = s` for all `s ∈ [0, ℓ(z)]` (hence `F_{g'}(γ'_z(s)) = F_g(γ_z(s))` everywhere). -/
theorem cv_global_same_time {ℓ : ℝ} (hℓ : 0 < ℓ)
    (S_set : Set ℝ) (hS_sub : S_set ⊆ Set.Icc 0 ℓ) (hS_closed : IsClosed S_set)
    (τ : ℝ → ℝ) (hτ_cont : ContinuousOn τ S_set) (hτ_surj : τ '' S_set = Set.Icc 0 ℓ)
    (hτ_deriv : ∀ s ∈ S_set,
      Tendsto (fun s' => (τ s' - τ s) / (s' - s)) (𝓝[S_set \ {s}] s) (𝓝 1)) :
    S_set = Set.Icc 0 ℓ ∧ ∀ s ∈ Set.Icc 0 ℓ, τ s = s :=
  closed_set_deriv_one_eq_id hℓ S_set hS_sub hS_closed τ hτ_cont hτ_surj hτ_deriv

/-! ### Proposition `cv:cone` (10.2), Theorem `cv:cover` (10.1), `cv:main` (6.1), `cv:regular` (6.2), `thm:B` -/

/-- **Proposition `cv:cone` (10.2) — Core Bootstrap Contradiction:** -/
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
    False :=
  PartI.ci_cone_contradiction v hne F M δ C C_int hC hCint hF_nn hM_nn hF_zero hδ_zero
    hest hinterp hweak_match

/-- **Theorem `cv:cover` (10.1):** Countable closed `(N, r)`-Lipschitz-graph cover of
exceptional metrics in `C(M)`. -/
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
    CoveredByLipGraphs ctx.diff N (ExceptionalLensMetric ctx) :=
  coveredByLipGraphs_of_countable_pieces ι A₀ r split hcontY hcontZ θ₀ C_lip hC_nn hlip hcov

/-- **Theorem `cv:main` (6.1(b)):** For a generic `Q`-family `G : Q → C(M)`, every metric
`G(q)` (`q ∈ Q`) is lens rigid on every complete open set `D ⊆ G_g`. -/
theorem cv_main_b {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : LensMetricContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff) (hQ₀ : F.Q₀ = ∅)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalLensMetric ctx))
    -- Lemma cv:invariants (9.3): open dense set of families with F_{G(q)} injective immersion for N = 2n + k + 1
    (hinv_od : IsOpen {G : Fam | ∀ q : Q, ctx.InvariantsImmersion (2 * n + k + 1) (F.eval G q)} ∧
      Dense {G : Fam | ∀ q : Q, ctx.InvariantsImmersion (2 * n + k + 1) (F.eval G q)})
    -- Proposition cv:global (9.4): non-exceptional + injective immersion invariants → boundary isometry
    (hglobal : ∀ (g : ctx.Metric) (comp : ctx.Comparison),
      ctx.SameLensOnComplete g comp → ¬ ctx.ExceptionalPair g comp →
      ctx.InvariantsImmersion (2 * n + k + 1) g → ctx.BoundaryIsometric g comp) :
    IsResidual {G : Fam | ∀ q : Q, LensRigidComplete ctx (F.eval G q)} := by
  have h1 := isResidual_avoid_coveredByLipGraphs_all hQ F hQ₀ (hdiff ▸ hcov)
  have h2 := isResidual_of_isOpen_dense hinv_od.1 hinv_od.2
  refine (isResidual_inter h1 h2).mono ?_
  intro G ⟨hnot_exc, hinv⟩ q comp hsame
  have hnot_pair : ¬ ctx.ExceptionalPair (F.eval G q) comp := fun hex =>
    hnot_exc q ⟨comp, hsame, hex⟩
  exact hglobal (F.eval G q) comp hsame hnot_pair (hinv q)

/-- **Theorem `cv:main` (6.1(a)):** Single-metric specialization (`Q = Unit`, `k = 0`). -/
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
    IsResidual {g : ctx.Metric | LensRigidComplete ctx g} := by
  have hinv_od' :
      IsOpen {G : ctx.Metric | ∀ q : Unit, ctx.InvariantsImmersion (2 * n + 0 + 1) (F.eval G q)} ∧
      Dense {G : ctx.Metric | ∀ q : Unit, ctx.InvariantsImmersion (2 * n + 0 + 1) (F.eval G q)} := by
    have heq : {G : ctx.Metric | ∀ q : Unit, ctx.InvariantsImmersion (2 * n + 0 + 1) (F.eval G q)} =
        {g : ctx.Metric | ctx.InvariantsImmersion (2 * n + 1) g} := by
      ext g; simp [heval g]
    rw [heq]; exact hinv_od
  have h := cv_main_b ctx Witnesses.pointParamManifold F hdiff hQ₀ hcov hinv_od'
    (fun g comp hs hne hi => hglobal g comp hs hne hi)
  refine h.mono ?_
  intro g hg
  simpa [heval g] using hg ()

/-- **Main Theorem `thm:B` (Theorem B — Lens Data Rigidity for Generic Families):**
For a generic `Q`-family `G` of metrics on `M` (`n ≥ 3`) with strictly convex boundary,
every metric `g = G(q)` is determined by its full lens data among all compact connected
Riemannian manifolds `(M', g')` with strictly convex boundary and a **regular** metric `g'`. -/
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
    IsResidual {G : Fam | ∀ q : Q, LensRigidRegular ctx (F.eval G q)} := by
  refine (cv_main_b ctx hQ F hdiff hQ₀ hcov hinv_od hglobal).mono ?_
  intro G hG q comp hreg hfull
  exact hG q comp (ctx.complete_of_full_regular (F.eval G q) comp hreg hfull)

/-- **Corollary `cv:regular` (6.2):** For all `g` in a residual subset of the open set
`R(M)` of regular metrics, every regular comparison metric with the same lens data is
isometric to `(M, g)`. -/
theorem cv_regular {n : ℕ} (ctx : LensMetricContext n)
    (hres : IsResidual {g : ctx.Metric | LensRigidComplete ctx g}) :
    IsResidual {g : ctx.RegularSet | LensRigidRegular ctx g.1} := by
  rcases hres with ⟨U, hU, hsub⟩
  refine ⟨fun m => Subtype.val ⁻¹' (U m), fun m => ?_, ?_⟩
  · refine ⟨(hU m).1.preimage continuous_subtypeVal, ?_⟩
    -- An open dense subset of C(M) intersects the open set R(M) in a dense subset of R(M)!
    rw [dense_iff_inter_open]
    intro V hV ⟨⟨x, hxR⟩, hxV⟩
    rcases isOpen_induced_iff.mp hV with ⟨W, hW_open, hW_eq⟩
    have hWR_open : IsOpen (W ∩ ctx.RegularSet) := hW_open.inter ctx.isOpen_regular
    have hWR_ne : (W ∩ ctx.RegularSet).Nonempty := ⟨x, by
      have : (⟨x, hxR⟩ : ctx.RegularSet) ∈ Subtype.val ⁻¹' W := hW_eq ▸ hxV
      exact this, hxR⟩
    rcases dense_iff_inter_open.mp (hU m).2 (W ∩ ctx.RegularSet) hWR_open hWR_ne with
      ⟨y, ⟨hyW, hyR⟩, hyU⟩
    refine ⟨⟨y, hyR⟩, ?_, hyU⟩
    rw [← hW_eq]
    exact hyW
  · intro ⟨g, hgR⟩ hg comp hreg hfull
    have hgU : g ∈ ⋂ m, U m := mem_iInter.mpr fun m => mem_iInter.mp hg m
    exact hsub hgU comp (ctx.complete_of_full_regular g comp hreg hfull)

/-! ### Proposition `cv:examples` (6.3): Concrete Regular Metric Examples -/

/-- **Proposition `cv:examples` (6.3(c),(d),(e)) — Concrete Analytic Guarantees:**
1. (c) Concave Jacobi comparison gives conjugate points on the product manifold `S × ℝ^{n-2}`.
2. (d),(e) Nonnegative Jacobi ODE (`f''/f ≥ 0` for convex `f > 0`) forbids conjugate points
   along every line in `{|y| ≤ 1} × {p}`. -/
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
    (∃ t ∈ Set.Ioc a b, J₁ t = 0) ∧ (∀ t ∈ Set.Icc t₁ t₂, J₂ t = 0) :=
  ⟨conjugate_point_of_concave_jacobi hη0 hη1 J₁ J₁' b hb hJ₁_deriv hJ₁'_anti hJ₁a hJ₁'a,
   no_two_zeros_of_nonneg_jacobi_ode ht J₂ J₂' q hq hJ₂_deriv hJ₂'_deriv h0_1 h0_2⟩

end GenericRigidity.PartII
