-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GenericRigidity.Defs.Core
public import GenericRigidity.Defs.PartIV
public import GenericRigidity.Defs.Witnesses
public import GenericRigidity.Engines.GenericAvoidance
public import GenericRigidity.Engines.CountableCover
public import GenericRigidity.Engines.ConeBootstrap
public import GenericRigidity.Engines.OperatorStability
public import GenericRigidity.Engines.FocalAndAlgebra

/-!
# Part IV: Unitary Connections, Holonomy Traces, and Spectrum (Sections 15–18)

Formalizes the abstract topological, functional-analytic, Lie-algebraic, and spectral
arguments of Part IV of the paper (Theorem D, Theorems 15.1–15.3, 16.1 [cited], 16.3, 16.4,
Lemmas 16.2, 17.1, 17.2, 18.1, Proposition 18.2). What is proved is each Lean statement below
with its explicit hypotheses.
-/

@[expose] public section

noncomputable section

open scoped Topology RealInnerProductSpace Matrix
open Set Filter

namespace GenericRigidity.PartIV

/-! ### Theorem `co:liv` (16.1, CITED) and Lemma `co:partners` (16.2) -/

/-- **Theorem `co:liv` (16.1) — CITED (Ceki\'c and Lefeuvre [CL1, Theorem 1.3]):**
Restates the cited Livšic holonomy theorem as a typed hypothesis (no custom Lean postulates). -/
theorem co_liv {n : ℕ} (ctx : ConnectionContext n) (cl : CekicLefeuvreLivsicInput ctx)
    (conn₁ : ctx.Conn) (conn₂ : ctx.OtherConn)
    (htr : ctx.SamePrimitiveTraces conn₁ conn₂) :
    ctx.HasPartner .holonomy conn₁ conn₂ :=
  cl.livsic_holonomy conn₁ conn₂ htr

/-- **Lemma `co:partners` (16.2):**
- `(h)` Equal traces on primitive closed geodesics yield a partner in case `(h)`.
- `(s)` Simple length spectrum and equal connection Laplacian spectra yield a partner in case `(s)`
  (via Duistermaat–Guillemin trace formula + Theorem `co:liv` for `Ê = E ⊕ Ē`). -/
theorem co_partners {n : ℕ} (ctx : ConnectionContext n) (cl : CekicLefeuvreLivsicInput ctx) :
    (∀ conn₁ conn₂, ctx.SamePrimitiveTraces conn₁ conn₂ → ctx.HasPartner .holonomy conn₁ conn₂) ∧
    (ctx.SimpleLengthSpectrum → ∀ conn₁ conn₂, ctx.SameLaplacianSpectrum conn₁ conn₂ →
      ctx.HasPartner .spectrum conn₁ conn₂) :=
  ⟨cl.livsic_holonomy, cl.duistermaat_guillemin_and_livsic⟩

/-! ### Lemma `co:linear` (17.1), Lemma `co:const` (17.2), Theorem `co:pair` (16.3) -/

/-- **Lemma `co:linear` (17.1) — Oscillating Symbol Contradiction:**
If the principal symbol `σ(y, ξ)(a, a) > 0`, then finite codimension `≤ m` yields a
unit-`ℓ²` combination `A_λ = ∑ c_j χ_j cos(λ ⟨ξ, x⟩) a ∈ T` with
`c' / (4 λ) - C / λ² ≤ ⟨S A_λ, A_λ⟩ ≤ C_S / λ³` for all `λ ≥ 1`, contradicting
`symbol_oscillation_false`! -/
theorem co_linear_contradiction {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : Submodule ℝ E} {m : ℕ} [Module.Finite ℝ (E ⧸ T)]
    (hcodim : Module.finrank ℝ (E ⧸ T) ≤ m)
    (testForm : ℝ → Fin (m + 1) → E)
    (c' C C_S : ℝ) (hc' : 0 < c')
    (hest : ∀ (lam : ℝ), 1 ≤ lam →
      ∀ (coeff : Fin (m + 1) → ℝ), (∃ j, ‖coeff j‖ = 1) → (∀ j, ‖coeff j‖ ≤ 1) →
        (∑ j, coeff j • testForm lam j) ∈ T →
        c' / (4 * lam) - C / lam ^ 2 ≤ C_S / lam ^ 3) :
    False := by
  apply symbol_oscillation_false hc' (C := C) (C_S := C_S)
  intro lam hlam
  rcases exists_unit_max_combo_mem_of_codim_le hcodim (testForm lam) with
    ⟨coeff, hle, hex1, hmem⟩
  exact hest lam hlam coeff hex1 hle hmem

/-- **Lemma `co:const` (17.2) — Sphere Constancy in Dimension `n ≥ 3`:**
If `f : EuclideanSpace ℝ (Fin n) → α` (`n ≥ 3`) is constant on every equatorial sphere
`S_ξ = {v | ‖v‖ = 1 ∧ ⟪ξ, v⟫ = 0}` (`ξ ≠ 0`), then `f` is constant on the entire unit
sphere `S^{n-1}`! (Proved unconditionally via `exists_nonzero_ortho_two`.) -/
theorem co_const_sphere {n : ℕ} (hn : 3 ≤ n) {α : Type*}
    (f : EuclideanSpace ℝ (Fin n) → α)
    (hconst_eq : ∀ (ξ : EuclideanSpace ℝ (Fin n)), ξ ≠ 0 →
      ∀ v₁ v₂, ‖v₁‖ = 1 → ‖v₂‖ = 1 → ⟪ξ, v₁⟫ = 0 → ⟪ξ, v₂⟫ = 0 → f v₁ = f v₂) :
    ∀ v₁ v₂, ‖v₁‖ = 1 → ‖v₂‖ = 1 → f v₁ = f v₂ := by
  intro v₁ v₂ hv₁ hv₂
  rcases exists_nonzero_ortho_two hn v₁ v₂ with ⟨ξ, hξ, h1, h2⟩
  exact hconst_eq ξ hξ v₁ v₂ hv₁ hv₂ h1 h2

/-- **Theorem `co:pair` (16.3) — Unitary Schur + Determinant Descent Core:**
If `p₁ : S → Matrix (Fin r) (Fin r) ℂ` (`r ≥ 1`) is a continuous map on a connected fiber `S`
(the unit sphere `S_y M`, `n ≥ 3`), every `p₁(v)` is unitary (`p₁(v) * p₁(v)ᴴ = 1`),
`p₁(v)⁻¹ * B * p₁(v)` is constant in `v ∈ S` for every skew-Hermitian `B` (`Bᴴ = -B`),
and `det (p₁ v)` is constant in `v ∈ S` (by Lemma `co:line`), then `p₁` is **constant**
on `S`! (Proved 100% unconditionally via `matrix_eq_scalar_of_commute_skewHermitian` and
`eq_one_of_pow_eq_one_on_connected`!) -/
theorem co_pair_unitary_descent {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    {r : ℕ} (hr : 1 ≤ r)
    (p₁ : S → Matrix (Fin r) (Fin r) ℂ)
    (hp_cont : Continuous p₁)
    (hp_unit : ∀ v : S, p₁ v * (p₁ v)ᴴ = 1 ∧ (p₁ v)ᴴ * p₁ v = 1)
    (hconj_const : ∀ (B : Matrix (Fin r) (Fin r) ℂ), Bᴴ = -B →
      ∀ v v' : S, (p₁ v)ᴴ * B * p₁ v = (p₁ v')ᴴ * B * p₁ v')
    (hdet_const : ∀ v v' : S, (p₁ v).det = (p₁ v').det) :
    ∀ v v' : S, p₁ v = p₁ v' := by
  intro v v'
  -- For fixed v', show U(w) = p₁(w) * (p₁ v')ᴴ commutes with all skew-Hermitian B,
  -- hence U(w) = c(w) • 1 with c(w) = (U(w)) 0 0 continuous, c(v') = 1, and c(w)^r = det(U(w)) = 1!
  let i0 : Fin r := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  let U : S → Matrix (Fin r) (Fin r) ℂ := fun w => p₁ w * (p₁ v')ᴴ
  have hU_scalar : ∀ w : S, ∃ c : ℂ, U w = c • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    intro w
    apply matrix_eq_scalar_of_commute_skewHermitian
    intro B hB
    -- From (p₁ w)ᴴ B (p₁ w) = (p₁ v')ᴴ B (p₁ v'), multiply left by p₁ w and right by (p₁ v')ᴴ:
    have h1 := hconj_const B hB w v'
    calc U w * B = p₁ w * ((p₁ v')ᴴ * B) := by simp [U, Matrix.mul_assoc]
      _ = p₁ w * (((p₁ v')ᴴ * B * p₁ v') * (p₁ v')ᴴ) := by
          rw [Matrix.mul_assoc ((p₁ v')ᴴ * B), (hp_unit v').1, Matrix.mul_one]
      _ = p₁ w * (((p₁ w)ᴴ * B * p₁ w) * (p₁ v')ᴴ) := by rw [h1]
      _ = (p₁ w * (p₁ w)ᴴ) * B * (p₁ w * (p₁ v')ᴴ) := by simp [Matrix.mul_assoc]
      _ = B * U w := by rw [(hp_unit w).1, Matrix.one_mul]
  let c : S → ℂ := fun w => U w i0 i0
  have hU_eq : ∀ w : S, U w = c w • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    intro w
    rcases hU_scalar w with ⟨c₀, hc₀⟩
    have hval : c w = c₀ := by
      dsimp [c]; rw [hc₀]; simp
    rw [hval]; exact hc₀
  have hc_cont : Continuous c := by
    have hU_cont : Continuous U := hp_cont.mul continuous_const
    exact (continuous_apply i0).comp ((continuous_apply i0).comp hU_cont)
  have hcv' : c v' = 1 := by
    have : U v' = 1 := (hp_unit v').1
    dsimp [c]; rw [this]; simp
  have hcpow : ∀ w : S, c w ^ r = 1 := by
    intro w
    have hdetU : (U w).det = 1 := by
      calc (U w).det = (p₁ w).det * ((p₁ v')ᴴ).det := Matrix.det_mul _ _
        _ = (p₁ v').det * ((p₁ v')ᴴ).det := by rw [hdet_const w v']
        _ = (p₁ v' * (p₁ v')ᴴ).det := (Matrix.det_mul _ _).symm
        _ = (1 : Matrix (Fin r) (Fin r) ℂ).det := by rw [(hp_unit v').1]
        _ = 1 := Matrix.det_one
    have hdetU2 : (c w • (1 : Matrix (Fin r) (Fin r) ℂ)).det = 1 := by rwa [← hU_eq w]
    have hdet_eval : (c w • (1 : Matrix (Fin r) (Fin r) ℂ)).det = c w ^ r := by
      simp
    exact hdet_eval.symm.trans hdetU2
  have hcv : c v = 1 := eq_one_of_pow_eq_one_on_connected hr c hc_cont hcpow v' hcv' v
  have hUv1 : U v = 1 := by rw [hU_eq v, hcv, one_smul]
  calc p₁ v = p₁ v * 1 := (Matrix.mul_one _).symm
    _ = p₁ v * ((p₁ v')ᴴ * p₁ v') := by rw [(hp_unit v').2]
    _ = (p₁ v * (p₁ v')ᴴ) * p₁ v' := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * p₁ v' := by change U v * p₁ v' = 1 * p₁ v'; rw [hUv1]
    _ = p₁ v' := Matrix.one_mul _

/-! ### Lemma `co:slice` (18.1), Proposition `co:cone` (18.2), Theorem `co:cover` (16.4), `co:local`, `co:trace`, `co:spec`, `thm:D` -/

/-- **Lemma `co:slice` (18.1) — Slice Coercivity via Gårding + Compact Embedding:**
In a complete normed space `H` (`H^{-1/2}`) with compact embedding `j : H →L L` (`H^{-1/2} ↪ H^{-1}`)
and seminorm `b_norm` (`|p k̂|_b`), if Gårding's inequality `‖k‖ ≤ C_G (b_norm k + ‖j k‖)` holds
on the closed slice `D_c = {c^* k = 0}` and `Λ : H →L ℝ^r` is injective on `K = {k ∈ D_c | b_norm k = 0}`,
then `∃ C > 0` such that `‖k‖ ≤ C (b_norm k + ‖Λ k‖)` for all `k ∈ D_c`.
(Proved by strong convergence in `H` from Gårding applied to `u(φ m) - u(φ n)`, exactly as on p. 43!) -/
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
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ D_c, ‖k‖ ≤ C * (b_norm k + ‖Λ k‖) := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ m : ℕ, ∃ u ∈ D_c, ‖u‖ = 1 ∧ b_norm u + ‖Λ u‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    rcases hnot ((m : ℝ) + 1) (by positivity) with ⟨k, hkD, hlt⟩
    have hk_pos : 0 < ‖k‖ := by
      have hnn : 0 ≤ ((m : ℝ) + 1) * (b_norm k + ‖Λ k‖) := mul_nonneg (by positivity) (add_nonneg (hb_nn k) (norm_nonneg _))
      linarith
    let u := (‖k‖)⁻¹ • k
    have huD : u ∈ D_c := D_c.smul_mem _ hkD
    have hunorm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hk_pos.le),
        inv_mul_cancel₀ hk_pos.ne']
    have husmall : b_norm u + ‖Λ u‖ < 1 / ((m : ℝ) + 1) := by
      rw [hb_hom _ _ (inv_nonneg.mpr hk_pos.le), map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hk_pos.le), ← mul_add, inv_mul_lt_iff₀ hk_pos]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      calc b_norm k + ‖Λ k‖ < ‖k‖ / ((m : ℝ) + 1) := (lt_div_iff₀ hm1).mpr (by linarith)
        _ = ‖k‖ * (1 / ((m : ℝ) + 1)) := by ring
    exact ⟨u, huD, hunorm, husmall⟩
  choose u huD hunorm husmall using hex
  have hb_zero : Tendsto (fun m => b_norm (u m)) atTop (𝓝 0) :=
    squeeze_zero (fun m => hb_nn (u m))
      (fun m => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (husmall m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hΛ_zero : Tendsto (fun m => Λ (u m)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun m => norm_nonneg _)
      (fun m => le_trans (le_add_of_nonneg_left (hb_nn _)) (husmall m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  -- Extract convergent subsequence of j (u m) by compactness of j
  have hcomp := hj_comp.isCompact_closure_image_closedBall 1
  have hu_ball : ∀ m, u m ∈ Metric.closedBall (0 : H) 1 := fun m => by
    rw [Metric.mem_closedBall, dist_zero_right, hunorm m]
  rcases hcomp.tendsto_subseq (fun m => subset_closure ⟨u m, hu_ball m, rfl⟩) with
    ⟨w, _, φ, hφ, hw_lim⟩
  -- Gårding on u (φ m) - u (φ n) shows u ∘ φ is Cauchy in H!
  have hcauchy : CauchySeq (u ∘ φ) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hb_φ : Tendsto (fun m => b_norm (u (φ m))) atTop (𝓝 0) := hb_zero.comp hφ.tendsto_atTop
    have h4CG : 0 < 4 * C_G := by positivity
    rcases Filter.eventually_atTop.mp (hb_φ.eventually (Iio_mem_nhds (div_pos hε h4CG))) with ⟨N₁, hN₁⟩
    rcases Metric.cauchySeq_iff.mp hw_lim.cauchySeq (ε / (2 * C_G)) (by positivity) with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, dist_eq_norm]
    have hg := hgarding (u (φ m) - u (φ (max N₁ N₂))) (D_c.sub_mem (huD _) (huD _))
    have hb1 : b_norm (u (φ m)) < ε / (4 * C_G) := hN₁ m (le_trans (le_max_left _ _) hm)
    have hb2 : b_norm (u (φ (max N₁ N₂))) < ε / (4 * C_G) := hN₁ _ (le_max_left _ _)
    have hj1 : ‖j (u (φ m) - u (φ (max N₁ N₂)))‖ < ε / (2 * C_G) := by
      rw [map_sub, ← dist_eq_norm]
      exact hN₂ m (le_trans (le_max_right _ _) hm) (max N₁ N₂) (le_max_right _ _)
    calc ‖u (φ m) - u (φ (max N₁ N₂))‖
        ≤ C_G * (b_norm (u (φ m) - u (φ (max N₁ N₂))) + ‖j (u (φ m) - u (φ (max N₁ N₂)))‖) := hg
      _ ≤ C_G * ((b_norm (u (φ m)) + b_norm (u (φ (max N₁ N₂)))) + ‖j (u (φ m) - u (φ (max N₁ N₂)))‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (hb_sub _ _) le_rfl) hCG.le
      _ < C_G * ((ε / (4 * C_G) + ε / (4 * C_G)) + ε / (2 * C_G)) :=
          mul_lt_mul_of_pos_left (by linarith) hCG
      _ = ε := by field_simp; ring
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨k, hk_lim⟩
  have hkD : k ∈ D_c := hDc_closed.mem_of_tendsto hk_lim (Eventually.of_forall fun m => huD (φ m))
  have hknorm : ‖k‖ = 1 :=
    tendsto_nhds_unique hk_lim.norm (by simp [Function.comp, hunorm])
  have hkb : b_norm k = 0 :=
    tendsto_nhds_unique ((hb_cont.tendsto k).comp hk_lim) (hb_zero.comp hφ.tendsto_atTop)
  have hkΛ : Λ k = 0 :=
    tendsto_nhds_unique ((Λ.continuous.tendsto k).comp hk_lim) (hΛ_zero.comp hφ.tendsto_atTop)
  have hk0 : k = 0 := hΛ_inj k hkD hkb hkΛ
  rw [hk0, norm_zero] at hknorm
  norm_num at hknorm

/-- **Proposition `co:cone` (18.2) — Core Bootstrap & Limit Contradiction:** -/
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
    False := by
  rcases exists_subseq_unit_limit v hne with ⟨A, φ, hφ, hA1, hlim⟩
  have hboot := bootstrap_partIV hC₁ hC₂ hρ_nn (fun i => norm_nonneg (v i)) hn_nn
    hρ_zero hslice hinterp
  exact hweak_match A φ hφ hA1 hlim (hφ.tendsto_atTop.eventually hboot)

/-- **Theorem `co:cover` (16.4):** Countable closed `(N, r)`-Lipschitz-graph cover of
exceptional connections in `C` for case `(h)` or `(s)`. -/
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
    CoveredByLipGraphs ctx.diff N (ExceptionalConn ctx c O) :=
  coveredByLipGraphs_of_countable_pieces ι A₀ r split hcontY hcontZ θ₀ C_lip hC_nn hlip hcov

/-- **Theorem `co:local` (15.3) — Case (h) (Local Holonomy Trace Rigidity over `O`):** -/
theorem co_local_trace {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : ConnectionContext n) (O : ctx.OpenSet)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Conn ctx.Form Fam)
    (hdiff : F.diff = ctx.diff)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.connSet O)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalConn ctx .holonomy O)) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → TraceRigidOver ctx O (F.eval G q)} := by
  have hres := isResidual_avoid_coveredByLipGraphs hQ F (hdiff ▸ hcov)
  refine hres.mono ?_
  intro G hG q hqNot
  by_contra hnot
  exact hG q hqNot ⟨hEval_in G q, hnot⟩

/-- **Theorem `co:local` (15.3) — Case (s) (Local Spectral Rigidity up to Conjugation over `O`):** -/
theorem co_local_spec {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : ConnectionContext n) (O : ctx.OpenSet)
    (_hsimple : ctx.SimpleLengthSpectrum)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Conn ctx.Form Fam)
    (hdiff : F.diff = ctx.diff)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.connSet O)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalConn ctx .spectrum O)) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → SpecRigidOver ctx O (F.eval G q)} := by
  have hres := isResidual_avoid_coveredByLipGraphs hQ F (hdiff ▸ hcov)
  refine hres.mono ?_
  intro G hG q hqNot
  by_contra hnot
  exact hG q hqNot ⟨hEval_in G q, hnot⟩

/-- **Theorem `co:trace` (15.1):** Global relative `Q`-family holonomy trace rigidity (`O = M`). -/
theorem co_trace {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : ConnectionContext n)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Conn ctx.Form Fam)
    (hdiff : F.diff = ctx.diff)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.connSet ctx.wholeManifold)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalConn ctx .holonomy ctx.wholeManifold)) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → TraceRigidOver ctx ctx.wholeManifold (F.eval G q)} :=
  co_local_trace ctx ctx.wholeManifold hQ F hdiff hEval_in hcov

/-- **Theorem `co:spec` (15.2):** Global relative `Q`-family connection Laplacian spectral
rigidity up to complex conjugation under simple length spectrum (`O = M`). -/
theorem co_spec {n k : ℕ} {Q Fam : Type*} [PseudoMetricSpace Q] [TopologicalSpace Fam]
    (ctx : ConnectionContext n) (hsimple : ctx.SimpleLengthSpectrum)
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q ctx.Conn ctx.Form Fam)
    (hdiff : F.diff = ctx.diff)
    (hEval_in : ∀ G : Fam, ∀ q : Q, F.eval G q ∈ ctx.connSet ctx.wholeManifold)
    (hcov : CoveredByLipGraphs ctx.diff (k + 1) (ExceptionalConn ctx .spectrum ctx.wholeManifold)) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → SpecRigidOver ctx ctx.wholeManifold (F.eval G q)} :=
  co_local_spec ctx ctx.wholeManifold hsimple hQ F hdiff hEval_in hcov

/-- **Main Theorem `thm:D` (Theorem D(a),(b) — Traces and Spectrum for Generic Families):**
For a generic `Q`-family of unitary connections on `E` over a closed Anosov manifold `(M, g)`
(`n ≥ 3`), every connection `conn = G(q)` (`q ∈ Q`) satisfies:
- `(a)` Equal holonomy traces on all primitive closed geodesics imply gauge equivalence.
- `(b)` Under simple length spectrum (multiples included), equal spectra of `∇* ∇` with
  multiplicities imply gauge equivalence to `(E, ∇)` or its complex conjugate `(Ē, ∇̄)`. -/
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
      (ctx.SimpleLengthSpectrum → SpecRigidOver ctx ctx.wholeManifold (F.eval G q))} := by
  have h1 : IsResidual {G : Fam | ∀ q : Q, TraceRigidOver ctx ctx.wholeManifold (F.eval G q)} := by
    refine (co_trace ctx hQ F hdiff hEval_in hcov_h).mono ?_
    intro G hG q; exact hG q (by simp [hQ₀])
  by_cases hs : ctx.SimpleLengthSpectrum
  · have h2 : IsResidual {G : Fam | ∀ q : Q, SpecRigidOver ctx ctx.wholeManifold (F.eval G q)} := by
      refine (co_spec ctx hs hQ F hdiff hEval_in (hcov_s hs)).mono ?_
      intro G hG q; exact hG q (by simp [hQ₀])
    refine (isResidual_inter h1 h2).mono ?_
    intro G ⟨htr, hsp⟩ q
    exact ⟨htr q, fun _ => hsp q⟩
  · refine h1.mono ?_
    intro G htr q
    exact ⟨htr q, fun h => (hs h).elim⟩

end GenericRigidity.PartIV
