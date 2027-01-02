-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GenericRigidity.Defs.Core
public import GenericRigidity.Defs.PartIII
public import GenericRigidity.Defs.Witnesses
public import GenericRigidity.Engines.GenericAvoidance
public import GenericRigidity.Engines.CountableCover
public import GenericRigidity.Engines.ConeBootstrap
public import GenericRigidity.Engines.OperatorStability
public import GenericRigidity.Engines.FocalAndAlgebra

/-!
# Part III: Closed Anosov Manifolds and Marked Length Spectrum (Sections 11–14)

Formalizes the abstract topological, functional-analytic, mixing-variance, and algebraic
arguments of Part III of the paper (Theorem C, Theorems 11.1–11.4, Lemmas 12.1, 13.1, 13.4,
14.2, Propositions 13.3, 13.5, 14.3). What is proved is each Lean statement below with its
explicit hypotheses.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Set Filter MeasureTheory

namespace GenericRigidity.PartIII

/-! ### Lemma `cl:small` (12.1): Exponential-mixing variance bound -/

/-- **Lemma `cl:small` (12.1, p. 32):**
Given exponential mixing (A3) and sub-action bounds (A4) (`∫ f + e = ∫ F ≥ 0`, `∫ (-f) + e ≥ 0`,
`x² = ∫ F² ≤ 2 C_sub b e`, correlation `|c(t)| ≤ min(2 x², C' b² exp(-σ |t|))`),
deduces BOTH `|∫ f| ≤ e` and `V(f, f) ≤ C * b * e * (1 + log (b / e))`. -/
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
        b * e * (1 + Real.log (b / e)) :=
  ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
   mixing_variance_bound_core hσ hC' hCsub he hbe hx_nn hx_sq corr hcorr_int hcorr_bdd1 hcorr_bdd2⟩

/-! ### Lemma `cl:closed` (13.1): Bounded linear match and closedness of `T` in `H^{-1/2}` -/

/-- **Lemma `cl:closed` (13.1):** Every `h ∈ T` admits a match `h' = M h` depending linearly
on `h` with `‖h'‖_{H^{-1/2}} ≤ C ‖h‖_{H^{-1/2}}`, and `T` is closed in `H^{-1/2}`. -/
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
    IsClosed (T : Set E) := by
  rcases exists_linear_match_map L.toLinearMap L' (fun x => ‖x‖) C T hT hcoer_orth with
    ⟨M, hM_eq, _, hM_bdd⟩
  refine ⟨⟨M, hM_eq, hM_bdd⟩, ?_⟩
  rw [← isSeqClosed_iff_isClosed]
  intro u h uT hu_lim
  have hcauchy : CauchySeq (fun n => M ⟨u n, uT n⟩) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hu_c : CauchySeq u := hu_lim.cauchySeq
    rcases Metric.cauchySeq_iff'.mp hu_c (ε / (C + 1)) (div_pos hε (by linarith)) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have h1 := hM_bdd (⟨u n, uT n⟩ - ⟨u N, uT N⟩)
    have h2 : ‖u n - u N‖ < ε / (C + 1) := by simpa [dist_eq_norm] using hN n hn
    calc ‖M (⟨u n, uT n⟩ - ⟨u N, uT N⟩)‖
        ≤ C * ‖u n - u N‖ := h1
      _ ≤ (C + 1) * ‖u n - u N‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left h2 (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨p_lim, hp_lim⟩
  have hL'_lim : Tendsto (fun n => L' (M ⟨u n, uT n⟩)) atTop (𝓝 (L' p_lim)) :=
    (L'.continuous.tendsto p_lim).comp hp_lim
  have hL_lim : Tendsto (fun n => L (u n)) atTop (𝓝 (L h)) :=
    (L.continuous.tendsto h).comp hu_lim
  have heq_fn : (fun n => L' (M ⟨u n, uT n⟩)) = (fun n => L (u n)) :=
    funext fun n => hM_eq ⟨u n, uT n⟩
  rw [heq_fn] at hL'_lim
  exact (hT h).mpr ⟨p_lim, tendsto_nhds_unique hL'_lim hL_lim⟩

/-! ### Proposition `cl:zero` (13.3), Lemma `cl:focal` (13.4), Proposition `cl:points` (13.5), Theorem `cl:pair` (11.4) -/

/-- **Proposition `cl:zero` (13.3):** Finite codimension `≤ m` of matched `H^{-1/2}` functions
supported in `K` forces `B = ∅` (every `0 ≠ J ∈ V_t(v)` has `DΨ J` vanishing uniquely):
choosing `m + 1` distributions `u_j` with disjoint wave front sets `{(y_j, s η_j)}` gives
a nontrivial linear combination `u = ∑ a_j u_j ∈ U`, contradicting `cl:wf(a),(b)`. -/
theorem cl_zero_contradiction {E : Type*} [AddCommGroup E] [Module ℂ E]
    {U : Submodule ℂ E} {m : ℕ} [Module.Finite ℂ (E ⧸ U)]
    (hcodim : Module.finrank ℂ (E ⧸ U) ≤ m)
    (u : Fin (m + 1) → E)
    (hwf_contradict : ∀ (a : Fin (m + 1) → ℂ) (j : Fin (m + 1)),
      a j ≠ 0 → (∑ i, a i • u i) ∈ U → False) :
    False := by
  rcases exists_nontrivial_combo_mem_of_codim_le hcodim u with ⟨a, ⟨j, hj⟩, hmem⟩
  exact hwf_contradict a j hj hmem

/-- **Lemma `cl:focal` (13.4):** Common focal time `c(v)` with `DΨ V_0(v) = V_{c(v)}(Ψ v)`
(proved unconditionally from `projective_focal_constancy`). -/
theorem cl_focal {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]
    (hW_ne : ∃ v : W, v ≠ 0)
    (s : W → ℝ)
    (hs_cont : ContinuousOn s {v : W | v ≠ 0})
    (hs_scale : ∀ (a : ℝ) (v : W), a ≠ 0 → v ≠ 0 → s (a • v) = s v)
    (hs_sub : ∀ s_star : ℝ, ∃ U : Submodule ℝ W, ∀ v : W, v ∈ U ↔ v = 0 ∨ s v = s_star) :
    ∃! c : ℝ, ∀ v : W, v ≠ 0 → s v = c := by
  rcases hW_ne with ⟨v₀, hv₀⟩
  refine ⟨s v₀, fun v hv => projective_focal_constancy s hs_cont hs_scale hs_sub v v₀ hv hv₀, ?_⟩
  intro c hc
  exact (hc v₀ hv₀).symm

/-- **Proposition `cl:points` (13.5) and `c = 0` Step of Theorem `cl:pair` (11.4):**
In dimension `n ≥ 3` (`dim S_x X = n - 1 ≥ 2`):
1. `ϖ_j J_i'(c) = ϖ_i J_j'(c)` implies `ϖ = 0` (so `F(v) = Θ(x)` is constant on `S_x X`).
2. `c` constant and odd on `S_x X` (`c(-v) = -c(v)` by `Ψ(-v) = -Ψ(v)`) implies `c = 0`. -/
theorem cl_points_and_time {E S : Type*} [AddCommGroup E] [Module ℝ E]
    [Nonempty S] [Neg S] {n : ℕ} (hn : 3 ≤ n)
    (J' : Fin (n - 1) → E) (hJ' : LinearIndependent ℝ J')
    (ϖ : Fin (n - 1) → ℝ) (hsymm : ∀ i j, ϖ j • J' i = ϖ i • J' j)
    (c : S → ℝ) (hconst : ∀ v₁ v₂, c v₁ = c v₂) (hodd : ∀ v, c (-v) = -c v) :
    (∀ i, ϖ i = 0) ∧ (∀ v, c v = 0) :=
  ⟨varpi_eq_zero_of_symm_linIndep (by omega) J' hJ' ϖ hsymm,
   eq_zero_of_const_and_odd c hconst hodd⟩

/-- **Theorem `cl:pair` (11.4):** Equivalence of `(a)` finite codimension, `(b)` all smooth
tensors supported in `O` have a match, and `(c)` `ψ`-equivariant isometric immersion
`Θ : Õ → X'` with `dΘ = Ψ` (and for `O = S`, global marked isometry). -/
theorem cl_pair {n : ℕ} (ctx : AnosovContext n) (O : ctx.OpenSet)
    (g : ctx.Metric) (p : ctx.Partner g)
    (h_c_to_b : ctx.IsometricImmersionWithConj O g p → PairAllMatched ctx O g p)
    (h_supp_K : ∀ (K : ctx.CompactIn O) (u : ctx.FunK K), ctx.scaleMetric g u ∈ ctx.SupportedIn O)
    (h_a_to_c : PairFiniteCodim ctx O g p → ctx.IsometricImmersionWithConj O g p) :
    (PairFiniteCodim ctx O g p ↔ PairAllMatched ctx O g p) ∧
    (PairAllMatched ctx O g p ↔ ctx.IsometricImmersionWithConj O g p) ∧
    (O = ctx.wholeManifold → (PairFiniteCodim ctx O g p ↔ ctx.MarkedIsometric g p)) := by
  have h_b_to_a : PairAllMatched ctx O g p → PairFiniteCodim ctx O g p := by
    intro hb K
    let := ctx.addFunK K
    let := ctx.modFunK K
    have htop : (ctx.Matched g p).comap (ctx.scaleMetric g (K := K)) = ⊤ := by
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
  exact ⟨fun ha => (ctx.withConj_whole_iff g p).mp (h_a_to_c ha),
    fun hm => h_b_to_a (h_c_to_b ((ctx.withConj_whole_iff g p).mpr hm))⟩

/-! ### Lemma `cl:slice` (14.2), Proposition `cl:cone` (14.3), Theorem `cl:cover` (11.3), `cl:conf`, `cl:fam`, `thm:C` -/

/-- **Lemma `cl:slice` (14.2):** `dim K = dim K_{g'} = r` and slice coercivity
`‖k‖_{H^{-1/2}} ≤ C (V'(π^* k, π^* k)^{1/2} + |∫ π^* k dμ'| + |Λ(k)|)`. -/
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
      ‖k‖ ≤ C * (q k + ‖Λ k‖) :=
  slice_isomorphism_and_coercivity G_img K_g' K_orth D_c R hR_Dc hR_G hR_ker_sub hdisj
    q hq_nn hq_inv C₀ hC₀ hcoer Λ hΛ_inj

/-- **Proposition `cl:cone` (14.3) — Core Bootstrap & Limit Contradiction:**
Combines `bootstrap_partIII` (`ρ_i ≤ ε_i^(7/8)`) with unit-sphere extraction `h_i → h ∈ Y`
to contradict `Y ∩ T = 0`. -/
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
    False := by
  rcases exists_subseq_unit_limit v hne with ⟨h, φ, hφ, hh1, hlim⟩
  have hboot := bootstrap_partIII hC₁ hC₂ hθ0 hθ1 hρ_nn (fun i => norm_nonneg (v i)) hn_nn
    hρ_zero hslice hinterp
  exact hweak_match h φ hφ hh1 hlim (hφ.tendsto_atTop.eventually hboot)

/-- **Theorem `cl:cover` (11.3):** Countable closed `(N, r)`-Lipschitz-graph cover of
non-rigid Anosov metrics in `C` over `O` (with `C^3` norm). -/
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
    CoveredByLipGraphs ctx.diff N (NonRigidOver ctx O) :=
  coveredByLipGraphs_of_countable_pieces ι A₀ r split hcontY hcontZ θ₀ C_lip hC_nn hlip hcov

/-- **Theorem `cl:conf` (11.2):** Relative conformal local rigidity over nonempty open `O ⊆ S`
for smooth `Q`-families fixed on a closed subset `Q₀ ⊆ Q`. -/
theorem cl_conf {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : AnosovContext n) (O : ctx.OpenSet)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.metricSet O)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (NonRigidOver ctx O)) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → RigidOver ctx O (F.eval G q)} := by
  have hres := isResidual_avoid_coveredByLipGraphs hQ F (hdiff ▸ hcov)
  refine hres.mono ?_
  intro G hG q hqNot
  by_contra hnot
  exact hG q hqNot ⟨hEval_in G q, hnot⟩

/-- **Theorem `cl:fam` (11.1):** Relative `Q`-family marked length spectrum rigidity
(`G = G₀` on closed `Q₀ ⊆ Q`; rigid for all `q ∈ Q \ Q₀`). -/
theorem cl_fam {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : AnosovContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.metricSet ctx.wholeManifold)
    (hwhole_marked : ∀ g, RigidOver ctx ctx.wholeManifold g → MarkedRigid ctx g)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (NonRigidOver ctx ctx.wholeManifold)) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → MarkedRigid ctx (F.eval G q)} := by
  refine (cl_conf ctx ctx.wholeManifold hQ F hdiff hEval_in hcov).mono ?_
  intro G hG q hqNot
  exact hwhole_marked (F.eval G q) (hG q hqNot)

/-- **Main Theorem `thm:C` (Theorem C — Marked Length Spectrum Rigidity for Generic Anosov Families):**
Specialization of `cl:fam` to `Q₀ = ∅`: for a generic `Q`-family of Anosov metrics on `S` (`n ≥ 3`),
every metric `G(q)` (`q ∈ Q`) is marked-length rigid among all closed Anosov manifolds `(M', g')`
(inducing `ψ` up to conjugacy; homotopic to `id` for `M' = S, ψ = id`, with isotopy left open). -/
theorem thm_C {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : AnosovContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Metric ctx.Tensor Fam)
    (hdiff : F.diff = ctx.diff) (hQ₀ : F.Q₀ = ∅)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.metricSet ctx.wholeManifold)
    (hwhole_marked : ∀ g, RigidOver ctx ctx.wholeManifold g → MarkedRigid ctx g)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (NonRigidOver ctx ctx.wholeManifold)) :
    IsResidual {G : Fam | ∀ q : Q, MarkedRigid ctx (F.eval G q)} := by
  refine (cl_fam ctx hQ F hdiff hEval_in hwhole_marked hcov).mono ?_
  intro G hG q
  exact hG q (by simp [hQ₀])

end GenericRigidity.PartIII
