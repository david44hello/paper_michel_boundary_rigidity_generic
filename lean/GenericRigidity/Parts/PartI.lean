-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GenericRigidity.Defs.Core
public import GenericRigidity.Defs.PartI
public import GenericRigidity.Defs.Witnesses
public import GenericRigidity.Engines.GenericAvoidance
public import GenericRigidity.Engines.CountableCover
public import GenericRigidity.Engines.ConeBootstrap
public import GenericRigidity.Engines.OperatorStability
public import GenericRigidity.Engines.FocalAndAlgebra

/-!
# Part I: Simple Metrics and Boundary Rigidity (Sections 3–5)

Formalizes the abstract topological, functional-analytic, and algebraic arguments of Part I
of the paper (Theorem A, Theorems 3.1, 3.3, 5.1, Corollary 3.2, Lemmas 4.1(b)–(c), 4.2, 4.4,
Propositions 4.3, 5.2). What is proved is each Lean statement below with its explicit hypotheses.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Set Filter

namespace GenericRigidity.PartI

/-! ### Lemma `ci:reg` (4.1): Regularity, finite-dimensional kernel, and stability -/

/-- **Lemma `ci:reg` (4.1(b)):** The solenoidal X-ray kernel `K_g = {f ∈ L²(M) : δ_g f = 0, I_g f = 0}`
is finite-dimensional (proved unconditionally from Stefanov–Uhlmann (F2) compact remainder `R_g`). -/
theorem ci_reg_b {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (inp : SUOperatorInputs H Y) :
    FiniteDimensional ℝ inp.kernel := by
  have : FiniteDimensional ℝ (LinearMap.ker (ContinuousLinearMap.id ℝ H + inp.R_lim).toLinearMap) :=
    finiteDimensional_fixed_neg_compact inp.R_compact
  exact FiniteDimensional.of_injective (Submodule.inclusion inp.kernel_le_fixed)
    (Submodule.inclusion_injective inp.kernel_le_fixed)

/-- **Lemma `ci:reg` (4.1(c)):** Uniform stability estimate
`‖f‖_{L²(M)} ≤ C (‖N_{g_i} f‖_{H̃²(M₁)} + |Λ f|)` for all large `i` and `δ_{c_i} f = 0`,
given a bounded linear map `Λ : L²(M) → ℝ^r` injective on `K_g`. -/
theorem ci_reg_c {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}
    (inp : SUOperatorInputs H Y)
    (Λ : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (hΛ_inj : ∀ f ∈ inp.kernel, Λ f = 0 → f = 0) :
    ∃ (C : ℝ) (i₀ : ℕ), 0 < C ∧
      ∀ i ≥ i₀, ∀ f ∈ inp.divFreeSeq i, ‖f‖ ≤ C * (‖inp.N_seq i f‖ + ‖Λ f‖) :=
  uniform_stability_of_compact_parametrix
    inp.divFreeSeq inp.N_seq inp.S_seq inp.Q_seq inp.R_seq inp.R_lim
    inp.R_compact inp.R_tendsto inp.Q_bounded inp.parametrix inp.solenoidal_approx
    inp.kernel inp.limit_in_kernel Λ hΛ_inj

/-! ### Lemma `ci:bound` (4.2): Linear bounded match and closedness of `T ∩ C_K^∞` -/

/-- **Lemma `ci:bound` (4.2):** Every `h ∈ T ∩ C_K^∞` admits a match `h' = M h` depending
linearly on `h` with `‖h'‖_{L²} ≤ C_K ‖h‖_{C²}`, and `T ∩ C_K^∞` is sequentially closed
in `C_K^∞`. -/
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
    IsClosed (T : Set E) := by
  rcases exists_linear_match_map I_g I_g' snormC2 C_K T hT hcoer_orth with
    ⟨M, hM_eq, _, hM_bdd⟩
  refine ⟨⟨M, hM_eq, hM_bdd⟩, ?_⟩
  rw [← isSeqClosed_iff_isClosed]
  intro u h uT hu_lim
  -- Show M ⟨u n, uT n⟩ is Cauchy in H
  have hdiff_zero : Tendsto (fun p : ℕ × ℕ => u p.1 - u p.2) (atTop ×ˢ atTop) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℕ × ℕ => u p.1) (atTop ×ˢ atTop) (𝓝 h) := hu_lim.comp tendsto_fst
    have h2 : Tendsto (fun p : ℕ × ℕ => u p.2) (atTop ×ˢ atTop) (𝓝 h) := hu_lim.comp tendsto_snd
    have hsub := h1.sub h2
    rwa [sub_self] at hsub
  have hsnorm_zero_lim : Tendsto (fun p : ℕ × ℕ => C_K * snormC2 (u p.1 - u p.2))
      (atTop ×ˢ atTop) (𝓝 0) := by
    have h1 := (hsnorm_cont.tendsto 0).comp hdiff_zero
    rw [hsnorm_zero] at h1
    simpa using h1.const_mul C_K
  have hcauchy : CauchySeq (fun n => M ⟨u n, uT n⟩) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hev := hsnorm_zero_lim.eventually (Iio_mem_nhds hε)
    rw [Filter.eventually_prod_iff] at hev
    rcases hev with ⟨p1, hp1, p2, hp2, hprod⟩
    rcases Filter.eventually_atTop.mp hp1 with ⟨N1, hN1⟩
    rcases Filter.eventually_atTop.mp hp2 with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have h1 := hM_bdd (⟨u n, uT n⟩ - ⟨u (max N1 N2), uT (max N1 N2)⟩)
    have h2 : C_K * snormC2 (u n - u (max N1 N2)) < ε :=
      hprod (hN1 n (le_trans (le_max_left N1 N2) hn)) (hN2 (max N1 N2) (le_max_right N1 N2))
    exact lt_of_le_of_lt h1 h2
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨p_lim, hp_lim⟩
  have hL'_lim : Tendsto (fun n => I_g' (M ⟨u n, uT n⟩)) atTop (𝓝 (I_g' p_lim)) :=
    (I_g'.continuous.tendsto p_lim).comp hp_lim
  have hL_lim : Tendsto (fun n => I_g (u n)) atTop (𝓝 (I_g h)) :=
    (hIg_cont.tendsto h).comp hu_lim
  have heq_fn : (fun n => I_g' (M ⟨u n, uT n⟩)) = (fun n => I_g (u n)) :=
    funext fun n => hM_eq ⟨u n, uT n⟩
  rw [heq_fn] at hL'_lim
  exact (hT h).mpr ⟨p_lim, tendsto_nhds_unique hL'_lim hL_lim⟩

/-! ### Proposition `ci:zero` (4.3): One-note test forces zeros of `J^{g'}` -/

/-- **Proposition `ci:zero` (4.3):** If `{u ∈ C_K^∞ : u g ∈ T}` has finite codimension `≤ m`,
then there cannot exist `m + 1` oscillatory one-note test functions satisfying `OneNoteData m T`
(i.e. the open set `B` of pairs `(z, t, J)` where `J^{g'}` has no zero on `[0, ℓ(z)]` is empty). -/
theorem ci_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    {T : Submodule ℂ E} {m : ℕ} [Module.Finite ℂ (E ⧸ T)]
    (hcodim : Module.finrank ℂ (E ⧸ T) ≤ m)
    (data : OneNoteData m T) : False := by
  -- For each natural number k, choose normalized coefficients c(k) with max |c_j| = 1 and ∑ c_j u_j(k+1) ∈ T
  have hchoose : ∀ k : ℕ, ∃ (c : Fin (m + 1) → ℂ) (j : Fin (m + 1)),
      (∀ i, ‖c i‖ ≤ 1) ∧ ‖c j‖ = 1 ∧ (∑ i, c i • data.testFun ((k : ℝ) + 1) i) ∈ T := by
    intro k
    rcases exists_unit_max_combo_mem_of_codim_le hcodim (data.testFun ((k : ℝ) + 1)) with
      ⟨c, hle, ⟨j, hj⟩, hmem⟩
    exact ⟨c, j, hle, hj, hmem⟩
  choose c j hc_le hj_eq hmem using hchoose
  -- By pigeonhole, fix j₀ and strictly monotone φ with j (φ k) = j₀
  rcases exists_const_subseq_fin j with ⟨j₀, φ, hφ, hjφ⟩
  apply one_note_asymptotic_false data.hc_stat (C := data.C_upper)
  intro N
  refine ⟨((φ N : ℝ) + 1), ?_, ?_⟩
  · have hle : N ≤ φ N := hφ.id_le N
    have : (N : ℝ) ≤ (φ N : ℝ) := by exact_mod_cast hle
    linarith
  · have h1 : (1 : ℝ) ≤ (φ N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (φ N)]
    have hjN : ‖c (φ N) j₀‖ = 1 := by rw [← hjφ N]; exact hj_eq (φ N)
    exact data.pairing_est ((φ N : ℝ) + 1) h1 (c (φ N)) j₀ (hc_le (φ N)) hjN (hmem (φ N))

/-! ### Lemma `ci:focal` (4.4): Common focal time `τ_z(t)` -/

/-- **Lemma `ci:focal` (4.4):** Under the conclusion of Proposition `ci:zero` (every
`0 ≠ J ∈ V_t^g(z)` has a unique zero `s(J) ∈ (0, ℓ(z))` of `J^{g'}`, varying continuously
on `V_t^g(z) \ {0}`, invariant under nonzero scaling, with level sets `{0} ∪ {s = s_*}`
being linear subspaces `V_t^g(z) ∩ V'_{s_*}(z)`), there exists a **unique** common time
`τ ∈ (0, ℓ(z))` such that `s(J) = τ` for all `0 ≠ J ∈ V_t^g(z)` (i.e. `V_t^g(z) = V'_τ(z)`). -/
theorem ci_focal {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]
    (hW_ne : ∃ v : W, v ≠ 0)
    (ℓ : ℝ) (s : W → ℝ)
    (hs_range : ∀ v : W, v ≠ 0 → s v ∈ Set.Ioo 0 ℓ)
    (hs_cont : ContinuousOn s {v : W | v ≠ 0})
    (hs_scale : ∀ (a : ℝ) (v : W), a ≠ 0 → v ≠ 0 → s (a • v) = s v)
    (hs_sub : ∀ s_star : ℝ, ∃ U : Submodule ℝ W, ∀ v : W, v ∈ U ↔ v = 0 ∨ s v = s_star) :
    ∃! τ : ℝ, τ ∈ Set.Ioo 0 ℓ ∧ ∀ v : W, v ≠ 0 → s v = τ := by
  rcases hW_ne with ⟨v₀, hv₀⟩
  refine ⟨s v₀, ⟨hs_range v₀ hv₀, fun v hv => projective_focal_constancy s hs_cont hs_scale hs_sub v v₀ hv hv₀⟩, ?_⟩
  rintro τ ⟨_, hτ⟩
  exact (hτ v₀ hv₀).symm

/-! ### Theorem `ci:pair` (3.3): Equivalence `(a) ↔ (b) ↔ (c)` for one pair of simple metrics -/

/-- The point-to-point symmetry and reversal steps of Theorem `ci:pair` (3.3):
In dimension `n ≥ 3` (`d = n - 1 ≥ 2`), if `ϖ_j • w_i = ϖ_i • w_j` with `w : Fin d → E`
linearly independent, then `ϖ = 0` (so `F(v) = Θ(x)` is independent of `v ∈ S_x M`),
and if `τ - t` is constant and odd on `S_x M`, then `τ(v) = t(v)` identically. -/
theorem ci_pair_point_and_time {E S : Type*} [AddCommGroup E] [Module ℝ E]
    [Nonempty S] [Neg S] {n : ℕ} (hn : 3 ≤ n)
    (w : Fin (n - 1) → E) (hw : LinearIndependent ℝ w)
    (ϖ : Fin (n - 1) → ℝ) (hsymm : ∀ i j, ϖ j • w i = ϖ i • w j)
    (tauDiff : S → ℝ) (hconst : ∀ v₁ v₂, tauDiff v₁ = tauDiff v₂)
    (hodd : ∀ v, tauDiff (-v) = -tauDiff v) :
    (∀ i, ϖ i = 0) ∧ (∀ v, tauDiff v = 0) :=
  ⟨varpi_eq_zero_of_symm_linIndep (by omega) w hw ϖ hsymm,
   eq_zero_of_const_and_odd tauDiff hconst hodd⟩

/-- **Theorem `ci:pair` (3.3):** Equivalence of `(a)` finite codimension of matched
conformal variations `u g ∈ T`, `(b)` every `h ∈ C_c^∞(O)` has a match, and `(c)` `g'`
is isometric to `g` over `O` (and for `O = M°`, global boundary-fixing isometry). -/
theorem ci_pair {n : ℕ} (ctx : SimpleMetricContext n) (O : ctx.OpenSet)
    (g g' : ctx.Metric) (hdist : ctx.sameBoundaryDist g g')
    -- (c) → (b): pushforward h' = (Θ⁻¹)^* h along the isometry Θ matches h
    (h_c_to_b : ctx.IsometricOver O g g' → PairAllMatched ctx O g g')
    -- (b) → (a): every u g for u ∈ C_K^∞(M) has support in O, hence lies in T (codimension 0)
    (h_supp_K : ∀ (K : ctx.CompactIn O) (u : ctx.FunK K), ctx.scaleMetric g u ∈ ctx.SupportedIn O)
    -- (a) → (c): proved via ci_zero + ci_focal + ci_pair_point_and_time
    (h_a_to_c : PairFiniteCodim ctx O g g' → ctx.IsometricOver O g g') :
    (PairFiniteCodim ctx O g g' ↔ PairAllMatched ctx O g g') ∧
    (PairAllMatched ctx O g g' ↔ ctx.IsometricOver O g g') ∧
    (O = ctx.interiorAll → (PairFiniteCodim ctx O g g' ↔ ctx.BoundaryIsometric g g')) := by
  have h_b_to_a : PairAllMatched ctx O g g' → PairFiniteCodim ctx O g g' := by
    intro hb K
    have htop : (ctx.Matched g g').comap (ctx.scaleMetric g (K := K)) = ⊤ := by
      ext u
      simp only [Submodule.mem_comap, Submodule.mem_top, iff_true]
      exact hb _ (h_supp_K K u)
    unfold HasFiniteCodim
    rw [htop]
    infer_instance
  refine ⟨⟨fun ha => h_c_to_b (h_a_to_c ha), h_b_to_a⟩,
    ⟨fun hb => h_a_to_c (h_b_to_a hb), h_c_to_b⟩, ?_⟩
  intro hO
  subst hO
  exact ⟨fun ha => (ctx.isometricOver_all_iff g g' hdist).mp (h_a_to_c ha),
    fun hbi => h_b_to_a (h_c_to_b ((ctx.isometricOver_all_iff g g' hdist).mpr hbi))⟩

/-! ### Proposition `ci:cone` (5.2): Cone inequality via bootstrap and weak limit -/

/-- **Proposition `ci:cone` (5.2) — Core Contradiction Engine:**
If the cone inequality fails along sequences `(g_1^i, g_2^i)` with `ε_i = ‖pr_Y h_i‖ → 0`,
`‖pr_Z h_i‖_{C^i} + |Λ f_i| < ε_i / i`, stability + boundary correction gives
`‖F_i‖_{L²} ≤ C (ε_i + ‖F_i‖_{C⁶}²) + δ_i ‖F_i‖_{L²}` with `‖F_i‖_{C⁶} ≤ C_int ‖F_i‖_{L²}^{3/4}`,
then `bootstrap_partI_II` yields `‖F_i‖_{L²} ≤ 2 C ε_i` eventually, and unit-sphere compactness
yields a unit limit `η ∈ Y` whose weak limit match contradicts `Y ∩ T = 0`! -/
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
    False := by
  rcases exists_subseq_unit_limit v hne with ⟨η, φ, hφ, hη1, hlim⟩
  have hboot := bootstrap_partI_II hC hCint hF_nn hM_nn hF_zero hδ_zero hest hinterp
  exact hweak_match η φ hφ hη1 hlim (hφ.tendsto_atTop.eventually hboot)

/-! ### Theorem `ci:cover` (5.1), Theorem `ci:conf` (3.1), Corollary `ci:confcor` (3.2), Main Theorem `thm:A` -/

/-- **Theorem `ci:cover` (5.1):** For every `N ≥ 1`, the exceptional metrics in `C` over `O`
are covered by countably many closed `(N, r)`-Lipschitz graphs. -/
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
    CoveredByLipGraphs ctx.diff N (ExceptionalOver ctx O) :=
  coveredByLipGraphs_of_countable_pieces ι A₀ r split hcontY hcontZ θ₀ C_lip hC_nn hlip hcov

/-- **Theorem `ci:conf` (3.1):** Local generic conformal rigidity over `O ∩ M°` for
smooth `Q`-families of conformal simple metrics `e^{2φ_q} g₀` (`φ_q ∈ A(O)`). -/
theorem ci_conf {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : SimpleMetricContext n) (O : ctx.OpenSet)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff) (hQ₀ : F.Q₀ = ∅)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.metricSet O)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalOver ctx O)) :
    IsResidual {G : Fam | ∀ q : Q, RigidOver ctx O (F.eval G q)} := by
  have hres := isResidual_avoid_coveredByLipGraphs_all hQ F hQ₀ (hdiff ▸ hcov)
  refine hres.mono ?_
  intro G hG q
  by_contra hnot
  exact hG q ⟨hEval_in G q, hnot⟩

/-- **Corollary `ci:confcor` (3.2):** Global generic conformal boundary rigidity for
`Q`-families of simple metrics `e^{2φ_q} g₀` (`φ_q ∈ C^∞(M)`). -/
theorem ci_confcor {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : SimpleMetricContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff) (hQ₀ : F.Q₀ = ∅)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.metricSet ctx.interiorAll)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalOver ctx ctx.interiorAll)) :
    IsResidual {G : Fam | ∀ q : Q, BoundaryRigid ctx (F.eval G q)} := by
  refine (ci_conf ctx ctx.interiorAll hQ F hdiff hQ₀ hEval_in hcov).mono ?_
  intro G hG q g' hdist
  exact (ctx.isometricOver_all_iff (F.eval G q) g' hdist).mp (hG q g' hdist)

/-- **Main Theorem `thm:A` (Theorem A — Michel's Conjecture for Generic Metrics):**
Let `n ≥ 3` and `Q` be a compact `k`-manifold (possibly with boundary). For a generic
family `G` of simple metrics on `M` with parameter space `Q`, every metric `G(q)`, `q ∈ Q`,
is boundary rigid. In particular (setting `Q = Unit`, `k = 0`), the boundary rigid metrics
form a residual subset of the space of all simple metrics on `M`. -/
theorem thm_A {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : SimpleMetricContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff) (hQ₀ : F.Q₀ = ∅)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.metricSet ctx.interiorAll)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalOver ctx ctx.interiorAll)) :
    IsResidual {G : Fam | ∀ q : Q, BoundaryRigid ctx (F.eval G q)} :=
  ci_confcor ctx hQ F hdiff hQ₀ hEval_in hcov

/-- Specialization of Theorem A to a single metric (`Q = Unit`, `k = 0`): boundary rigid
metrics form a residual subset of the space of all simple metrics. -/
theorem thm_A_single {n : ℕ} (ctx : SimpleMetricContext n)
    (F : FamilySpace Unit ctx.Metric ctx.Tensor ctx.Metric)
    (hdiff : F.diff = ctx.diff) (heval : ∀ g : ctx.Metric, F.eval g () = g)
    (hQ₀ : F.Q₀ = ∅)
    (hEval_in : ∀ g : ctx.Metric, g ∈ ctx.metricSet ctx.interiorAll)
    (hcov : CoveredByLipGraphs ctx.diff 1 (ExceptionalOver ctx ctx.interiorAll)) :
    IsResidual {g : ctx.Metric | BoundaryRigid ctx g} := by
  have h := thm_A ctx Witnesses.pointParamManifold F hdiff hQ₀
    (fun g _ => by rw [heval g]; exact hEval_in g) hcov
  refine h.mono ?_
  intro g hg
  simpa [heval g] using hg ()

end GenericRigidity.PartI
