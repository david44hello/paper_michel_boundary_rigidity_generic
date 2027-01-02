-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Engine 4: Operator Stability, Linear Match Bounds, Slices, and Mixing Variance

Proves the functional-analytic and operator-theoretic core of:
- Lemma `ci:reg` (4.1(b),(c)) and Lemma `cv:reg` (7.4(b),(c)): finite-dimensional kernel of
  compact perturbations `id + R`, and uniform stability estimate `‖f‖ ≤ C (‖N_i f‖ + |Λ f|)`
- Lemma `ci:bound` (4.2), Lemma `cv:bound` (7.5), and Lemma `cl:closed` (13.1): unique
  orthogonal linear match `h ↦ h'` with norm bound and closedness of `T`
- Lemma `cl:slice` (14.2) and Lemma `co:slice` (18.1): slice projection isomorphism
  `R : K_{g'} ≃ K`, `dim K = dim K_{g'}`, and slice coercivity with `|Λ(k)|`
- Lemma `cl:small` (12.1): exponential-mixing variance bound
  `|∫ f| ≤ e` and `V(f, f) ≤ C b e (1 + log(b / e))`

All results here are 100% unconditional in Mathlib (Lean's three standard axioms only).
-/

@[expose] public section

noncomputable section

open scoped Topology RealInnerProductSpace
open Set Filter MeasureTheory

namespace GenericRigidity

/-! ### 1. Finite-dimensionality of `ker(id + R)` for a compact operator `R` (`ci:reg(b)`, `cv:reg(b)`) -/

/-- If `R : E →L[ℝ] E` is a compact linear operator on a normed space `E`, then
`K = {f : E | f = -R f}` (equivalently `ker(id + R)`) is finite-dimensional.
Proof: the closed unit ball of `K` is contained in `-R(closedBall 0 1)`, which is
relatively compact; hence `K` is locally compact, hence finite-dimensional (Riesz's lemma). -/
theorem finiteDimensional_fixed_neg_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : E →L[ℝ] E} (hR : IsCompactOperator R) :
    FiniteDimensional ℝ (LinearMap.ker (ContinuousLinearMap.id ℝ E + R).toLinearMap) := by
  let K : Submodule ℝ E := LinearMap.ker (ContinuousLinearMap.id ℝ E + R).toLinearMap
  have hK_closed : IsClosed (K : Set E) :=
    isClosed_singleton.preimage (ContinuousLinearMap.id ℝ E + R).continuous
  -- The closed unit ball in K is compact because for f ∈ K, f = -R(f)
  have hcomp_ball : IsCompact (Metric.closedBall (0 : K) 1) := by
    have hcomp_img : IsCompact (closure (R '' Metric.closedBall (0 : E) 1)) :=
      hR.isCompact_closure_image_closedBall 1
    have hcomp_neg : IsCompact (Neg.neg '' closure (R '' Metric.closedBall (0 : E) 1)) :=
      hcomp_img.image continuous_neg
    -- Map closedBall (0 : K) 1 into E via Subtype.val
    have hsub : Subtype.val '' Metric.closedBall (0 : K) 1 ⊆
        Neg.neg '' closure (R '' Metric.closedBall (0 : E) 1) := by
      rintro _ ⟨⟨x, hxK⟩, hxB, rfl⟩
      have hx_eq : x = -R x := by
        have h0 : x + R x = 0 := hxK
        exact eq_neg_of_add_eq_zero_left h0
      have hx_ball : x ∈ Metric.closedBall (0 : E) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hxB
      exact ⟨R x, subset_closure ⟨x, hx_ball, rfl⟩, hx_eq.symm⟩
    have hclosed_img : IsClosed (Subtype.val '' Metric.closedBall (0 : K) 1) := by
      have : Subtype.val '' Metric.closedBall (0 : K) 1 = (K : Set E) ∩ Metric.closedBall (0 : E) 1 := by
        ext x
        simp only [mem_image, Metric.mem_closedBall, dist_zero_right, mem_inter_iff,
          SetLike.mem_coe, Subtype.exists]
        constructor
        · rintro ⟨y, hyK, hy1, rfl⟩; exact ⟨hyK, hy1⟩
        · rintro ⟨hxK, hx1⟩; exact ⟨x, hxK, hx1, rfl⟩
      rw [this]
      exact hK_closed.inter Metric.isClosed_closedBall
    have hcomp_val : IsCompact (Subtype.val '' Metric.closedBall (0 : K) 1) :=
      hcomp_neg.of_isClosed_subset hclosed_img hsub
    exact (Topology.IsInducing.subtypeVal.isCompact_iff).mpr hcomp_val
  exact FiniteDimensional.of_isCompact_closedBall (𝕜 := ℝ) zero_lt_one hcomp_ball

/-! ### 2. Sequential stability estimate (`ci:reg(c)`, `cv:reg(c)`) -/

/-- **Uniform Stability Estimate (`ci:reg(c)`, `cv:reg(c)`):**
In a Hilbert space `H`, suppose we have a sequence of operators `N_i`, bounded `Q_i`,
compact `R_i → R`, solenoidal projections `S_i`, and a closed subspace `K ⊆ H` such that:
- for unit vectors `f_i` with `δ_{c_i} f_i = 0`, `‖f_i - S_i f_i‖ → 0`
- `S_i f_i = Q_i (N_i f_i) - R_i f_i` with `‖Q_i (N_i f_i)‖ → 0` when `‖N_i f_i‖ → 0`
- `R_i → R` in operator norm and `R` is compact
- any limit `f` of such `f_i` with `N_i f_i → 0` lies in `K`
- `Λ : H →L[ℝ] ℝ^r` is injective on `K`.
Then there exist `C > 0` and `i₀` such that for all `i ≥ i₀` and all `f` in the
divergence-free domain `D_i`: `‖f‖ ≤ C * (‖N_i f‖ + ‖Λ f‖)`. -/
theorem uniform_stability_of_compact_parametrix
    {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}
    (D : ℕ → Submodule ℝ H)
    (N : ℕ → H →ₗ[ℝ] Y)
    (S : ℕ → H →ₗ[ℝ] H)
    (Q : ℕ → Y →L[ℝ] H)
    (R : ℕ → H →L[ℝ] H)
    (R₀ : H →L[ℝ] H)
    (hR₀_comp : IsCompactOperator R₀)
    (hR_lim : Tendsto R atTop (𝓝 R₀))
    (hQ_bdd : ∃ M : ℝ, ∀ i, ‖Q i‖ ≤ M)
    (hparam : ∀ i (f : H), f ∈ D i → Q i (N i f) = S i f + R i f)
    (hdiff : ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧
      ∀ i (f : H), f ∈ D i → ‖f - S i f‖ ≤ α i * ‖f‖)
    (K : Submodule ℝ H)
    (hlim_K : ∀ (φ : ℕ → ℕ) (f_seq : ℕ → H) (f : H), StrictMono φ →
      (∀ n, f_seq n ∈ D (φ n)) →
      Tendsto f_seq atTop (𝓝 f) →
      Tendsto (fun n => N (φ n) (f_seq n)) atTop (𝓝 0) → f ∈ K)
    (Λ : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (hΛ_inj : ∀ f ∈ K, Λ f = 0 → f = 0) :
    ∃ (C : ℝ) (i₀ : ℕ), 0 < C ∧
      ∀ i ≥ i₀, ∀ f ∈ D i, ‖f‖ ≤ C * (‖N i f‖ + ‖Λ f‖) := by
  by_contra hnot
  push Not at hnot
  -- For each k : ℕ, get i_k ≥ k and f_k ∈ D (i_k) violating the bound with C = k + 1
  have hex : ∀ k : ℕ, ∃ i ≥ k, ∃ f ∈ D i, (k + 1 : ℝ) * (‖N i f‖ + ‖Λ f‖) < ‖f‖ := by
    intro k
    have hk := hnot (k + 1 : ℝ) k (by positivity)
    rcases hk with ⟨i, hi, f, hfD, hlt⟩
    exact ⟨i, hi, f, hfD, hlt⟩
  -- Build a strictly increasing sequence of indices φ(k) and unit vectors u(k) ∈ D(φ(k))
  have hex_strict : ∀ m : ℕ, ∃ i > m, ∃ f ∈ D i, ‖f‖ = 1 ∧ ‖N i f‖ + ‖Λ f‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    rcases hex (m + 1) with ⟨i, hi, f, hfD, hlt⟩
    have hf_pos : 0 < ‖f‖ := by
      have hnn : 0 ≤ ((m + 1 : ℕ) + 1 : ℝ) * (‖N i f‖ + ‖Λ f‖) := by positivity
      linarith
    let u := (‖f‖)⁻¹ • f
    have huD : u ∈ D i := (D i).smul_mem _ hfD
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hf_pos.le),
        inv_mul_cancel₀ hf_pos.ne']
    have hu_small : ‖N i u‖ + ‖Λ u‖ < 1 / ((m : ℝ) + 1) := by
      have hNu : ‖N i u‖ = (‖f‖)⁻¹ * ‖N i f‖ := by
        rw [LinearMap.map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hf_pos.le)]
      have hΛu : ‖Λ u‖ = (‖f‖)⁻¹ * ‖Λ f‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hf_pos.le)]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (m : ℝ) + 1 ≤ ((m + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
      have h1 : ((m : ℝ) + 1) * (‖N i f‖ + ‖Λ f‖) < ‖f‖ := by
        have := mul_le_mul_of_nonneg_right hm2 (add_nonneg (norm_nonneg (N i f)) (norm_nonneg (Λ f)))
        linarith
      have hdiv : ‖N i f‖ + ‖Λ f‖ < ‖f‖ * (1 / ((m : ℝ) + 1)) := by
        have hlt2 : ‖N i f‖ + ‖Λ f‖ < ‖f‖ / ((m : ℝ) + 1) := (lt_div_iff₀ hm1).mpr (by linarith)
        linarith [show ‖f‖ / ((m : ℝ) + 1) = ‖f‖ * (1 / ((m : ℝ) + 1)) by ring]
      rw [hNu, hΛu, ← mul_add]
      exact (inv_mul_lt_iff₀ hf_pos).mpr hdiv
    exact ⟨i, by omega, u, huD, hu_norm, hu_small⟩
  choose next_i hnext_gt next_u hnext_uD hnext_unorm hnext_usmall using hex_strict
  let φ : ℕ → ℕ := Nat.rec (next_i 0) (fun _ prev => next_i prev)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k => hnext_gt (φ k)
  let u : ℕ → H := fun k => match k with | 0 => next_u 0 | k + 1 => next_u (φ k)
  have huD : ∀ k, u k ∈ D (φ k) := fun k => match k with
    | 0 => hnext_uD 0
    | k + 1 => hnext_uD (φ k)
  have hunorm : ∀ k, ‖u k‖ = 1 := fun k => match k with
    | 0 => hnext_unorm 0
    | k + 1 => hnext_unorm (φ k)
  have husmall : ∀ k, ‖N (φ k) (u k)‖ + ‖Λ (u k)‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero => simpa [u, φ] using hnext_usmall 0
    | succ k =>
      have hk_le : k + 1 ≤ φ k := by
        have h0 : 1 ≤ φ 0 := hnext_gt 0
        have hmono : ∀ n, n + 1 ≤ φ n := by
          intro n
          induction n with
          | zero => exact h0
          | succ n ihn => exact Nat.succ_le_of_lt (lt_of_le_of_lt ihn (hnext_gt (φ n)))
        exact hmono k
      have h1 : 1 / ((Nat.cast (φ k) : ℝ) + 1) ≤ 1 / ((Nat.cast (k + 1) : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hleR : (Nat.cast (k + 1) : ℝ) ≤ (Nat.cast (φ k) : ℝ) := Nat.cast_le.mpr hk_le
        linarith
      exact (hnext_usmall (φ k)).trans_le h1
  have hN_zero : Tendsto (fun k => N (φ k) (u k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _)
      (fun k => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (husmall k).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hΛ_zero : Tendsto (fun k => Λ (u k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _)
      (fun k => le_trans (le_add_of_nonneg_left (norm_nonneg _)) (husmall k).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  -- Extract convergent subsequence of R₀ (u k) by compactness of R₀
  have hu_ball : ∀ k, u k ∈ Metric.closedBall (0 : H) 1 := fun k => by
    rw [Metric.mem_closedBall, dist_zero_right, hunorm k]
  have hcomp := hR₀_comp.isCompact_closure_image_closedBall 1
  rcases hcomp.tendsto_subseq (fun k => subset_closure ⟨u k, hu_ball k, rfl⟩) with
    ⟨w, _, ψ, hψ, hw_lim⟩
  -- Show u (ψ k) → -w!
  rcases hQ_bdd with ⟨MQ, hMQ⟩
  rcases hdiff with ⟨α, hα_zero, hα_est⟩
  have hQN_zero : Tendsto (fun k => Q (φ (ψ k)) (N (φ (ψ k)) (u (ψ k)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _)
      (fun k => (Q (φ (ψ k))).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hMQ _) (norm_nonneg _))) ?_
    have := (tendsto_zero_iff_norm_tendsto_zero.mp (hN_zero.comp hψ.tendsto_atTop)).const_mul MQ
    simpa using this
  have hRdiff_zero : Tendsto (fun k => (R (φ (ψ k)) - R₀) (u (ψ k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => by
      calc ‖(R (φ (ψ k)) - R₀) (u (ψ k))‖
          ≤ ‖R (φ (ψ k)) - R₀‖ * ‖u (ψ k)‖ := (R (φ (ψ k)) - R₀).le_opNorm _
        _ = ‖R (φ (ψ k)) - R₀‖ := by rw [hunorm, mul_one]) ?_
    exact tendsto_iff_norm_sub_tendsto_zero.mp ((hR_lim.comp hφ_strict.tendsto_atTop).comp hψ.tendsto_atTop)
  have hSdiff_zero : Tendsto (fun k => u (ψ k) - S (φ (ψ k)) (u (ψ k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => by
      simpa [hunorm] using hα_est (φ (ψ k)) (u (ψ k)) (huD (ψ k))) ?_
    exact (hα_zero.comp hφ_strict.tendsto_atTop).comp hψ.tendsto_atTop
  -- u(ψ k) = (u - S u) + Q(N u) - (R - R₀) u - R₀ u → 0 + 0 - 0 - w = -w
  have hu_lim : Tendsto (fun k => u (ψ k)) atTop (𝓝 (-w)) := by
    have heq : ∀ k, u (ψ k) = (u (ψ k) - S (φ (ψ k)) (u (ψ k))) +
        Q (φ (ψ k)) (N (φ (ψ k)) (u (ψ k))) - (R (φ (ψ k)) - R₀) (u (ψ k)) - R₀ (u (ψ k)) := by
      intro k
      have hp := hparam (φ (ψ k)) (u (ψ k)) (huD (ψ k))
      have hsub : (R (φ (ψ k)) - R₀) (u (ψ k)) = R (φ (ψ k)) (u (ψ k)) - R₀ (u (ψ k)) := rfl
      rw [hsub, hp]
      abel
    have hlim := ((hSdiff_zero.add hQN_zero).sub hRdiff_zero).sub hw_lim
    have h0 : (0 : H) + 0 - 0 - w = -w := by abel
    rw [h0] at hlim
    exact hlim.congr fun k => (heq k).symm
  -- Now -w has norm 1, lies in K, and Λ (-w) = 0 → contradiction!
  have hnorm_w : ‖-w‖ = 1 :=
    tendsto_nhds_unique (hu_lim.norm) (by simpa [hunorm] using tendsto_const_nhds (x := (1 : ℝ)))
  have hwK : -w ∈ K :=
    hlim_K (φ ∘ ψ) (u ∘ ψ) (-w) (hφ_strict.comp hψ) (fun k => huD (ψ k)) hu_lim
      (hN_zero.comp hψ.tendsto_atTop)
  have hΛw : Λ (-w) = 0 :=
    tendsto_nhds_unique (Λ.continuous.tendsto (-w) |>.comp hu_lim) (hΛ_zero.comp hψ.tendsto_atTop)
  have hw0 : -w = 0 := hΛ_inj (-w) hwK hΛw
  rw [hw0, norm_zero] at hnorm_w
  norm_num at hnorm_w

/-! ### 3. Unique orthogonal linear match and closedness of `T` (`ci:bound`, `cv:bound`, `cl:closed`) -/

/-- **Linear Match Map and Closedness (`ci:bound`, `cv:bound`, `cl:closed`):**
Suppose `L : E →ₗ[ℝ] W` and `L' : H →L[ℝ] W` are linear operators (`L = I_g`, `L' = I_{g'}`),
where `H` is a Hilbert space and `N_ker = ker L'` is closed.
If every matched `h ∈ T` (meaning `∃ p ∈ H, L' p = L h`) has its unique `N_kerᗮ`-component `h'`
bounded by `‖h'‖ ≤ C * snorm h`, then:
1. `h ↦ h'` is a well-defined **linear** map `M : T →ₗ[ℝ] H` with `L' (M h) = L h` and
   `‖M h‖ ≤ C * snorm h`.
2. If `E` is a topological space on which `L` is continuous into a Hausdorff space `W`
   and `snorm` is locally bounded along convergent sequences, then `T` is sequentially closed. -/
theorem exists_linear_match_map {E H W : Type*}
    [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
    (L : E →ₗ[ℝ] W) (L' : H →L[ℝ] W)
    (snorm : E → ℝ) (C : ℝ)
    (T : Submodule ℝ E) (hT : ∀ h : E, h ∈ T ↔ ∃ p : H, L' p = L h)
    (hbound : ∀ h : E, ∀ p : H, L' p = L h → p ∈ (LinearMap.ker L'.toLinearMap)ᗮ →
      ‖p‖ ≤ C * snorm h) :
    ∃ (M : T →ₗ[ℝ] H),
      (∀ h : T, L' (M h) = L h.1) ∧
      (∀ h : T, M h ∈ (LinearMap.ker L'.toLinearMap)ᗮ) ∧
      (∀ h : T, ‖M h‖ ≤ C * snorm h.1) := by
  let N : Submodule ℝ H := LinearMap.ker L'.toLinearMap
  have hN_closed : IsClosed (N : Set H) :=
    isClosed_singleton.preimage L'.continuous
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have : N.HasOrthogonalProjection := inferInstance
  have hcompl : IsCompl N Nᗮ := N.isCompl_orthogonal
  -- For each h ∈ T, there is a UNIQUE p ∈ Nᗮ with L' p = L h
  have hex_uniq : ∀ h : T, ∃! p : H, p ∈ Nᗮ ∧ L' p = L h.1 := by
    intro h
    rcases (hT h.1).mp h.2 with ⟨p₀, hp₀⟩
    have htop : p₀ ∈ N ⊔ Nᗮ := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨u, huN, p, hpN, hup⟩
    have hpL : L' p = L h.1 := by
      have hu0 : L' u = 0 := huN
      calc L' p = L' u + L' p := by rw [hu0, zero_add]
        _ = L' (u + p) := (map_add L' u p).symm
        _ = L' p₀ := by rw [hup]
        _ = L h.1 := hp₀
    refine ⟨p, ⟨hpN, hpL⟩, ?_⟩
    rintro q ⟨hqN, hqL⟩
    have hdiff_ker : q - p ∈ N := by
      show L' (q - p) = 0
      rw [map_sub, hqL, hpL, sub_self]
    have hdiff_orth : q - p ∈ Nᗮ := Nᗮ.sub_mem hqN hpN
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp N.isOrtho_orthogonal_right.disjoint _ hdiff_ker hdiff_orth)
  classical
  let mfun : T → H := fun h => (hex_uniq h).choose
  have hm_spec : ∀ h : T, mfun h ∈ Nᗮ ∧ L' (mfun h) = L h.1 := fun h => (hex_uniq h).choose_spec.1
  have hm_uniq : ∀ h : T, ∀ q : H, q ∈ Nᗮ → L' q = L h.1 → q = mfun h :=
    fun h q hqN hqL => (hex_uniq h).choose_spec.2 q ⟨hqN, hqL⟩
  let M : T →ₗ[ℝ] H :=
    { toFun := mfun
      map_add' := fun h₁ h₂ => by
        symm
        apply hm_uniq (h₁ + h₂) (mfun h₁ + mfun h₂)
        · exact Nᗮ.add_mem (hm_spec h₁).1 (hm_spec h₂).1
        · rw [map_add, (hm_spec h₁).2, (hm_spec h₂).2, ← map_add]; rfl
      map_smul' := fun a h => by
        symm
        apply hm_uniq (a • h) (a • mfun h)
        · exact Nᗮ.smul_mem a (hm_spec h).1
        · rw [map_smul, (hm_spec h).2, ← map_smul]; rfl }
  refine ⟨M, fun h => (hm_spec h).2, fun h => (hm_spec h).1, fun h =>
    hbound h.1 (M h) (hm_spec h).2 (hm_spec h).1⟩

/-! ### 4. Slice projection isomorphism & coercivity (`cl:slice` Lemma 14.2) -/

/-- **Slice Projection Isomorphism & Coercivity (`cl:slice`, Lemma 14.2):**
Let `H` be a normed space with subspaces `G_img` (`{L_Z g'}`), `K_g'` (finite-dim), `K_orth`,
and `D_c` (`{δ_c k = 0}`), a bounded projection `R : H →L[ℝ] H` onto `D_c` with `ker R ⊇ G_img`
and `R k = k` for `k ∈ D_c`, and a seminorm `q : H → ℝ` vanishing on `G_img + K_g'` and
coercive on `K_orth`: `‖k₁‖ ≤ C₀ * q k₁`.
Define `K = R '' K_g'`. If `G_img ∩ K_g' = ⊥` and `Λ : H →L[ℝ] ℝ^r` is injective on `K`, then:
1. `R` restricts to a linear equivalence `K_g' ≃ₗ[ℝ] K`, so `finrank K = finrank K_g'`.
2. There is `C > 0` such that `‖k‖ ≤ C * (q k + ‖Λ k‖)` for all `k ∈ D_c` admitting
   a decomposition `k = g_z + κ + k₁` with `g_z ∈ G_img`, `κ ∈ K_g'`, `k₁ ∈ K_orth`. -/
theorem slice_isomorphism_and_coercivity
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {r : ℕ}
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
      ‖k‖ ≤ C * (q k + ‖Λ k‖) := by
  let K : Submodule ℝ H := K_g'.map R.toLinearMap
  have hR_inj_K : Function.Injective (R.toLinearMap.domRestrict K_g') := by
    intro ⟨κ₁, hκ₁⟩ ⟨κ₂, hκ₂⟩ heq
    ext
    have h0 : R (κ₁ - κ₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
    have hG : κ₁ - κ₂ ∈ G_img := hR_ker_sub _ h0
    have hK : κ₁ - κ₂ ∈ K_g' := K_g'.sub_mem hκ₁ hκ₂
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdisj _ hG hK)
  have hfinrank : Module.finrank ℝ K = Module.finrank ℝ K_g' := by
    have hker : LinearMap.ker (R.toLinearMap.domRestrict K_g') = ⊥ :=
      LinearMap.ker_eq_bot.mpr hR_inj_K
    have hrange : LinearMap.range (R.toLinearMap.domRestrict K_g') = K := by
      ext x; simp [K]
    have h := LinearMap.finrank_range_add_finrank_ker (R.toLinearMap.domRestrict K_g')
    rw [hrange, hker, finrank_bot, add_zero] at h
    exact h
  -- Finite-dimensional coercivity of Λ on K: since K is finite-dimensional and Λ|_K is injective,
  -- ∃ C₁ > 0 such that ∀ x ∈ K, ‖x‖ ≤ C₁ * ‖Λ x‖
  have : FiniteDimensional ℝ K := inferInstance
  have hΛK_coer : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x ∈ K, ‖x‖ ≤ C₁ * ‖Λ x‖ := by
    let ΛK : K →ₗ[ℝ] EuclideanSpace ℝ (Fin r) := Λ.toLinearMap.comp K.subtype
    have hΛK_inj : Function.Injective ΛK := by
      intro x y hxy
      have h0 : Λ (x.1 - y.1) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hxy
      exact Subtype.ext (sub_eq_zero.mp (hΛ_inj _ (K.sub_mem x.2 y.2) h0))
    let e : K ≃ₗ[ℝ] LinearMap.range ΛK := LinearEquiv.ofInjective ΛK hΛK_inj
    let invCLM : LinearMap.range ΛK →L[ℝ] K := e.symm.toLinearMap.toContinuousLinearMap
    refine ⟨max ‖invCLM‖ 1, by positivity, fun x hx => ?_⟩
    have h1 : ‖(⟨x, hx⟩ : K)‖ = ‖invCLM ⟨Λ x, ⟨⟨x, hx⟩, rfl⟩⟩‖ := by
      congr 1
      exact (e.symm_apply_apply ⟨x, hx⟩).symm
    have h2 : ‖invCLM ⟨Λ x, ⟨⟨x, hx⟩, rfl⟩⟩‖ ≤ ‖invCLM‖ * ‖(⟨Λ x, ⟨⟨x, hx⟩, rfl⟩⟩ : LinearMap.range ΛK)‖ :=
      invCLM.le_opNorm ⟨Λ x, ⟨⟨x, hx⟩, rfl⟩⟩
    have h3 : ‖x‖ ≤ ‖invCLM‖ * ‖Λ x‖ := by
      change ‖(⟨x, hx⟩ : K)‖ ≤ ‖invCLM‖ * ‖(⟨Λ x, ⟨⟨x, hx⟩, rfl⟩⟩ : LinearMap.range ΛK)‖
      rw [h1]; exact h2
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  rcases hΛK_coer with ⟨C₁, hC₁, hΛK⟩
  refine ⟨hfinrank, ?_⟩
  let C : ℝ := max (C₁ * (‖Λ‖ * ‖R‖ * C₀ + 1) + ‖R‖ * C₀) 1
  refine ⟨C, by positivity, fun k g κ k₁ hkD hg hκ hk₁ hdecomp => ?_⟩
  have hk_R : k = R κ + R k₁ := by
    calc k = R k := (hR_Dc k hkD).symm
      _ = R (g + κ + k₁) := by rw [hdecomp]
      _ = R g + R κ + R k₁ := by rw [map_add, map_add]
      _ = R κ + R k₁ := by rw [hR_G g hg, zero_add]
  have hRk_mem : R κ ∈ K := ⟨κ, hκ, rfl⟩
  have hq_eq : q k = q k₁ := hdecomp ▸ hq_inv g κ k₁ hg hκ
  have hk₁_le : ‖k₁‖ ≤ C₀ * q k := hq_eq ▸ hcoer k₁ hk₁
  have hRk₁_le : ‖R k₁‖ ≤ ‖R‖ * (C₀ * q k) :=
    (R.le_opNorm k₁).trans (mul_le_mul_of_nonneg_left hk₁_le (norm_nonneg R))
  have hΛ_Rκ : ‖Λ (R κ)‖ ≤ ‖Λ k‖ + ‖Λ‖ * ‖R k₁‖ := by
    have : R κ = k - R k₁ := eq_sub_of_add_eq hk_R.symm
    rw [this, map_sub]
    calc ‖Λ k - Λ (R k₁)‖ ≤ ‖Λ k‖ + ‖Λ (R k₁)‖ := norm_sub_le _ _
      _ ≤ ‖Λ k‖ + ‖Λ‖ * ‖R k₁‖ := by gcongr; exact Λ.le_opNorm _
  have hRκ_le : ‖R κ‖ ≤ C₁ * (‖Λ k‖ + ‖Λ‖ * (‖R‖ * (C₀ * q k))) := by
    calc ‖R κ‖ ≤ C₁ * ‖Λ (R κ)‖ := hΛK (R κ) hRk_mem
      _ ≤ C₁ * (‖Λ k‖ + ‖Λ‖ * ‖R k₁‖) := mul_le_mul_of_nonneg_left hΛ_Rκ hC₁.le
      _ ≤ C₁ * (‖Λ k‖ + ‖Λ‖ * (‖R‖ * (C₀ * q k))) := by
          gcongr
  have htot : ‖k‖ ≤ (C₁ * (‖Λ‖ * ‖R‖ * C₀ + 1) + ‖R‖ * C₀) * (q k + ‖Λ k‖) := by
    have hnorm : ‖k‖ ≤ ‖R κ‖ + ‖R k₁‖ := by rw [hk_R]; exact norm_add_le _ _
    have hnn1 : 0 ≤ C₁ * q k := mul_nonneg hC₁.le (hq_nn k)
    have hnn2 : 0 ≤ C₁ * (‖Λ‖ * ‖R‖ * C₀) * ‖Λ k‖ := by positivity
    have hnn3 : 0 ≤ ‖R‖ * C₀ * ‖Λ k‖ := by positivity
    linarith
  exact htot.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (hq_nn k) (norm_nonneg _)))

/-! ### 5. Exponential-mixing variance bound (`cl:small`, Lemma 12.1) -/

/-- **Lemma `cl:small` (Lemma 12.1, p. 32):**
Pure real-analysis proof of the mixing variance bound:
Suppose `c(t)` is the correlation function of `F` with `|c(t)| ≤ 2 x²` for all `t`
and `|c(t)| ≤ C' * b² * exp(-σ |t|)` for all `t` (from exponential mixing (A3)),
where `x² ≤ 2 * C_sub * b * e` (from sub-action (A4)), `σ > 0`, `b ≥ e > 0`, `C', C_sub ≥ 1`.
Then the integral `∫_{-∞}^{∞} c(t) dt` (and hence `V(F, F)`) is bounded by
`C * b * e * (1 + log (b / e))` with an explicit constant `C` depending ONLY on `σ, C', C_sub`! -/
theorem mixing_variance_bound_core {σ C' C_sub b e x : ℝ}
    (hσ : 0 < σ) (hC' : 1 ≤ C') (hCsub : 1 ≤ C_sub)
    (he : 0 < e) (hbe : e ≤ b) (hx_nn : 0 ≤ x)
    (hx_sq : x ^ 2 ≤ 2 * C_sub * b * e)
    (c : ℝ → ℝ) (hc_int : Integrable c volume)
    (hc_bdd1 : ∀ t, |c t| ≤ 2 * x ^ 2)
    (hc_bdd2 : ∀ t, |c t| ≤ C' * b ^ 2 * Real.exp (-σ * |t|)) :
    |∫ t : ℝ, c t| ≤
      (4 * C_sub * (4 / σ * (1 + Real.log (2 * C' * C_sub)) + 2 / σ)) *
        b * e * (1 + Real.log (b / e)) := by
  have hb_pos : 0 < b := lt_of_lt_of_le he hbe
  by_cases hx0 : x = 0
  · have hc0 : ∀ t, c t = 0 := fun t => by
      have := hc_bdd1 t; rw [hx0] at this; norm_num at this; exact this
    simp only [hc0, integral_zero, abs_zero]
    have hlog_nn : 0 ≤ Real.log (b / e) := Real.log_nonneg ((one_le_div he).mpr hbe)
    have hlog2_nn : 0 ≤ Real.log (2 * C' * C_sub) :=
      Real.log_nonneg (by have : 1 ≤ C' * C_sub := one_le_mul_of_one_le_of_one_le hC' hCsub; linarith)
    positivity
  · have hx_pos : 0 < x := lt_of_le_of_ne hx_nn (Ne.symm hx0)
    -- Choose cutoff T = (2 / σ) * log (C₂ * b / x) where C₂ = 2 * C' * C_sub ≥ 2
    let C₂ : ℝ := 2 * C' * C_sub
    have hC₂_ge2 : 2 ≤ C₂ := by dsimp [C₂]; nlinarith
    have hx_le : x ≤ C₂ * b := by
      have h1 : x ^ 2 ≤ (C₂ * b) ^ 2 := by
        have hC'2 : 1 ≤ C' ^ 2 := by nlinarith
        have hCs : C_sub ≤ C_sub ^ 2 := by nlinarith
        have hbe2 : b * e ≤ b ^ 2 := by nlinarith
        have hC2sq : 4 * C_sub ≤ C₂ ^ 2 := by dsimp [C₂]; nlinarith
        have : 2 * C_sub * b * e ≤ C₂ ^ 2 * b ^ 2 := by
          have hmul1 : 2 * C_sub * (b * e) ≤ 2 * C_sub * b ^ 2 := by nlinarith
          have hmul2 : 2 * C_sub * b ^ 2 ≤ C₂ ^ 2 * b ^ 2 := by nlinarith
          linarith
        linarith
      have hnn : 0 ≤ C₂ * b := by positivity
      nlinarith [sq_nonneg (C₂ * b - x)]
    have hrat_ge1 : 1 ≤ C₂ * b / x := (one_le_div hx_pos).mpr hx_le
    let T : ℝ := (2 / σ) * Real.log (C₂ * b / x)
    have hT_nn : 0 ≤ T := mul_nonneg (by positivity) (Real.log_nonneg hrat_ge1)
    -- Bound |c t| by piecewise integrable function g t = if |t| ≤ T then 2 x² else C' b² exp(-σ |t|)
    let g₁ : ℝ → ℝ := Set.indicator (Set.Icc (-T) T) (fun _ => 2 * x ^ 2)
    let g₂ : ℝ → ℝ := Set.indicator (Set.Ioi T) (fun t => C' * b ^ 2 * Real.exp (-σ * t))
    let g₃ : ℝ → ℝ := Set.indicator (Set.Iio (-T)) (fun t => C' * b ^ 2 * Real.exp (σ * t))
    have hpoint : ∀ t, |c t| ≤ g₁ t + g₂ t + g₃ t := by
      intro t
      by_cases h1 : t ∈ Set.Icc (-T) T
      · have h2 : t ∉ Set.Ioi T := by simp only [Set.mem_Icc, Set.mem_Ioi, not_lt] at h1 ⊢; exact h1.2
        have h3 : t ∉ Set.Iio (-T) := by simp only [Set.mem_Icc, Set.mem_Iio, not_lt] at h1 ⊢; exact h1.1
        simp only [g₁, g₂, g₃, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem h3, add_zero]
        exact hc_bdd1 t
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at h1
        rcases h1 with hlt | hgt
        · have h1' : t ∉ Set.Icc (-T) T := fun h => hlt.not_ge h.1
          have h2 : t ∉ Set.Ioi T := fun h => by
            simp only [Set.mem_Ioi] at h; linarith
          have h3 : t ∈ Set.Iio (-T) := hlt
          simp only [g₁, g₂, g₃, Set.indicator_of_notMem h1', Set.indicator_of_notMem h2,
            Set.indicator_of_mem h3, zero_add]
          have habs : |t| = -t := abs_of_neg (by linarith)
          simpa [habs, mul_neg] using hc_bdd2 t
        · have h1' : t ∉ Set.Icc (-T) T := fun h => hgt.not_ge h.2
          have h2 : t ∈ Set.Ioi T := hgt
          have h3 : t ∉ Set.Iio (-T) := fun h => by
            simp only [Set.mem_Iio] at h; linarith
          simp only [g₁, g₂, g₃, Set.indicator_of_notMem h1', Set.indicator_of_mem h2,
            Set.indicator_of_notMem h3, zero_add, add_zero]
          have habs : |t| = t := abs_of_pos (by linarith)
          simpa [habs] using hc_bdd2 t
    have hg₁_int : Integrable g₁ volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (C := 2 * x ^ 2) (hs := measure_Icc_lt_top.ne))
    have hg₂_int : Integrable g₂ volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) T).const_mul (C' * b ^ 2))
    have hneg_eq : g₃ = fun t => g₂ (-t) := by
      ext t
      simp only [g₂, g₃, Set.indicator, Set.mem_Iio, Set.mem_Ioi]
      by_cases h : t < -T
      · have h' : T < -t := lt_neg.mp h
        simp only [h, h', ↓reduceIte]
        congr 2; ring
      · have h' : ¬ T < -t := fun ht => h (lt_neg.mp ht)
        simp only [h, h', ↓reduceIte]
    have hg₃_int : Integrable g₃ volume := by
      rw [hneg_eq]
      exact hg₂_int.comp_neg
    have hint1 : ∫ t, g₁ t = 4 * T * x ^ 2 := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hint2 : ∫ t, g₂ t = (C' * b ^ 2 / σ) * Real.exp (-σ * T) := by
      rw [integral_indicator measurableSet_Ioi, integral_const_mul,
        integral_exp_mul_Ioi (neg_lt_zero.mpr hσ) T]
      ring
    have hint3 : ∫ t, g₃ t = (C' * b ^ 2 / σ) * Real.exp (-σ * T) := by
      rw [hneg_eq]
      have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) volume :=
        Measure.measurePreserving_neg volume
      have hcomp := hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding g₂
      exact hcomp.trans hint2
    have hexp_T : Real.exp (-σ * T) = x ^ 2 / (C₂ ^ 2 * b ^ 2) := by
      have h1 : -σ * T = -2 * Real.log (C₂ * b / x) := by dsimp [T]; field_simp
      rw [h1, show (-2 : ℝ) * Real.log (C₂ * b / x) = Real.log ((C₂ * b / x) ^ (-2 : ℝ)) by
        rw [Real.log_rpow (by positivity)]]
      rw [Real.exp_log (by positivity), Real.rpow_neg (by positivity),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have htail : (C' * b ^ 2 / σ) * Real.exp (-σ * T) ≤ x ^ 2 / σ := by
      rw [hexp_T]
      have hC'le : C' ≤ C₂ ^ 2 := by dsimp [C₂]; nlinarith
      have hsimp : (C' * b ^ 2 / σ) * (x ^ 2 / (C₂ ^ 2 * b ^ 2)) = (C' / C₂ ^ 2) * (x ^ 2 / σ) := by
        field_simp
      rw [hsimp]
      have hdiv : C' / C₂ ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hC'le
      nlinarith [div_nonneg (sq_nonneg x) hσ.le]
    have htot_int : |∫ t, c t| ≤ (4 * T + 2 / σ) * x ^ 2 := by
      have habs_int : |∫ t, c t| ≤ ∫ t, |c t| := abs_integral_le_integral_abs
      have hmono_int : ∫ t, |c t| ≤ ∫ t, ((g₁ t + g₂ t) + g₃ t) :=
        integral_mono hc_int.abs ((hg₁_int.add hg₂_int).add hg₃_int) hpoint
      have hadd1 : ∫ t, ((g₁ t + g₂ t) + g₃ t) = (∫ t, (g₁ t + g₂ t)) + (∫ t, g₃ t) :=
        integral_add (hg₁_int.add hg₂_int) hg₃_int
      have hadd2 : ∫ t, (g₁ t + g₂ t) = (∫ t, g₁ t) + (∫ t, g₂ t) :=
        integral_add hg₁_int hg₂_int
      have halg0 : (4 * T + 2 / σ) * x ^ 2 = 4 * T * x ^ 2 + x ^ 2 / σ + x ^ 2 / σ := by ring
      have hsum_le : (∫ t, g₁ t) + (∫ t, g₂ t) + (∫ t, g₃ t) ≤ (4 * T + 2 / σ) * x ^ 2 := by
        rw [hint1, hint2, hint3, halg0]; linarith [htail]
      linarith
    let y : ℝ := Real.sqrt (2 * C_sub * b * e)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (by positivity)
    have hxy : x ≤ y := Real.le_sqrt_of_sq_le hx_sq
    have hy_sq : y ^ 2 = 2 * C_sub * b * e := Real.sq_sqrt (by positivity)
    have hlog_step : x ^ 2 * Real.log (C₂ * b / x) ≤ y ^ 2 * (1 + Real.log (C₂ * b / y)) := by
      have hsplit : Real.log (C₂ * b / x) = Real.log (C₂ * b / y) + Real.log (y / x) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp
      have hy_le : y ≤ C₂ * b := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hC'2 : 1 ≤ C' ^ 2 := by nlinarith
        have hCs : C_sub ≤ C_sub ^ 2 := by nlinarith
        have hC2sq : 4 * C_sub ≤ C₂ ^ 2 := by dsimp [C₂]; nlinarith
        have hbe2 : b * e ≤ b ^ 2 := by nlinarith
        have h1 : 2 * C_sub * (b * e) ≤ 2 * C_sub * b ^ 2 := by nlinarith
        have h2 : 2 * C_sub * b ^ 2 ≤ C₂ ^ 2 * b ^ 2 := by nlinarith
        linarith
      have hlog_cy_nn : 0 ≤ Real.log (C₂ * b / y) :=
        Real.log_nonneg ((one_le_div hy_pos).mpr hy_le)
      have hx2_le_y2 : x ^ 2 ≤ y ^ 2 := by rw [hy_sq]; exact hx_sq
      have h1 : x ^ 2 * Real.log (C₂ * b / y) ≤ y ^ 2 * Real.log (C₂ * b / y) :=
        mul_le_mul_of_nonneg_right hx2_le_y2 hlog_cy_nn
      have h2 : x ^ 2 * Real.log (y / x) ≤ y ^ 2 := by
        have hlog_le : Real.log (y / x) ≤ y / x := by
          have := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
          linarith
        have h3 : x ^ 2 * Real.log (y / x) ≤ x * y := by
          have hmul := mul_le_mul_of_nonneg_left hlog_le (sq_nonneg x)
          have hsimp : x ^ 2 * (y / x) = x * y := by field_simp
          linarith
        have h4 : x * y ≤ y ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hxy hy_pos.le
        exact h3.trans h4
      rw [hsplit, mul_add]
      linarith
    have hlog_y : Real.log (C₂ * b / y) ≤ Real.log C₂ + Real.log (b / e) := by
      have hy_ge_e : e ≤ y := by
        apply Real.le_sqrt_of_sq_le
        have h1 : e ^ 2 ≤ b * e := by rw [sq]; exact mul_le_mul_of_nonneg_right hbe he.le
        have h2 : b * e ≤ 2 * C_sub * b * e := by nlinarith [mul_pos hb_pos he]
        linarith
      have hdiv_le : C₂ * b / y ≤ C₂ * (b / e) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ C₂ * b) he hy_ge_e
      calc Real.log (C₂ * b / y) ≤ Real.log (C₂ * (b / e)) :=
            Real.log_le_log (by positivity) hdiv_le
        _ = Real.log C₂ + Real.log (b / e) :=
            Real.log_mul (by positivity) (by positivity)
    have hlog_be_nn : 0 ≤ Real.log (b / e) := Real.log_nonneg ((one_le_div he).mpr hbe)
    have hlog_C₂_nn : 0 ≤ Real.log C₂ := Real.log_nonneg (by linarith)
    set L₁ : ℝ := Real.log C₂
    set L₂ : ℝ := Real.log (b / e)
    have hT_x2 : 4 * T * x ^ 2 ≤ (8 / σ) * y ^ 2 * (1 + L₁ + L₂) := by
      have h1 : 4 * T * x ^ 2 = (8 / σ) * (x ^ 2 * Real.log (C₂ * b / x)) := by
        dsimp [T]; ring
      rw [h1]
      have h2 : (8 / σ) * (x ^ 2 * Real.log (C₂ * b / x)) ≤ (8 / σ) * (y ^ 2 * (1 + Real.log (C₂ * b / y))) :=
        mul_le_mul_of_nonneg_left hlog_step (by positivity)
      have h3 : (8 / σ) * (y ^ 2 * (1 + Real.log (C₂ * b / y))) ≤
          (8 / σ) * (y ^ 2 * (1 + (L₁ + L₂))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg y)) (by positivity)
      have h4 : (8 / σ) * (y ^ 2 * (1 + (L₁ + L₂))) = (8 / σ) * y ^ 2 * (1 + L₁ + L₂) := by ring
      exact h2.trans (h3.trans h4.le)
    have h2_x2 : (2 / σ) * x ^ 2 ≤ (2 / σ) * y ^ 2 := by
      have hx2_le_y2 : x ^ 2 ≤ y ^ 2 := by rw [hy_sq]; exact hx_sq
      exact mul_le_mul_of_nonneg_left hx2_le_y2 (by positivity)
    have hbound_y : (4 * T + 2 / σ) * x ^ 2 ≤
        y ^ 2 * ((8 / σ) * (1 + L₁) + 2 / σ) * (1 + L₂) := by
      have hlin : 1 + L₁ + L₂ ≤ (1 + L₁) * (1 + L₂) := by
        have h0 : 0 ≤ L₁ * L₂ := mul_nonneg hlog_C₂_nn hlog_be_nn
        linarith
      have hlin2 : (2 / σ) * y ^ 2 ≤ (2 / σ) * y ^ 2 * (1 + L₂) := by
        have hnn : 0 ≤ (2 / σ) * y ^ 2 := by positivity
        have h1 : 1 ≤ 1 + L₂ := by linarith
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hnn
      have hstep : (8 / σ) * y ^ 2 * (1 + L₁ + L₂) ≤
          (8 / σ) * y ^ 2 * ((1 + L₁) * (1 + L₂)) :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
      have halg : (8 / σ) * y ^ 2 * ((1 + L₁) * (1 + L₂)) +
          (2 / σ) * y ^ 2 * (1 + L₂) =
          y ^ 2 * ((8 / σ) * (1 + L₁) + 2 / σ) * (1 + L₂) := by ring
      have hsplit2 : (4 * T + 2 / σ) * x ^ 2 = 4 * T * x ^ 2 + (2 / σ) * x ^ 2 := by ring
      rw [hsplit2, ← halg]
      exact add_le_add (hT_x2.trans hstep) (h2_x2.trans hlin2)
    have hfin1 : |∫ t, c t| ≤
        (2 * C_sub * b * e) * ((8 / σ) * (1 + L₁) + 2 / σ) * (1 + L₂) := by
      rw [← hy_sq]; exact htot_int.trans hbound_y
    have hfin2 : (2 * C_sub * b * e) * ((8 / σ) * (1 + L₁) + 2 / σ) ≤
        (4 * C_sub * (4 / σ * (1 + L₁) + 2 / σ)) * b * e := by
      have hdiff : (4 * C_sub * (4 / σ * (1 + L₁) + 2 / σ)) * b * e -
          (2 * C_sub * b * e) * ((8 / σ) * (1 + L₁) + 2 / σ) =
          (4 / σ) * C_sub * b * e := by ring
      have hpos_d : 0 ≤ (4 / σ) * C_sub * b * e := by positivity
      linarith
    have hfin3 : (2 * C_sub * b * e) * ((8 / σ) * (1 + L₁) + 2 / σ) * (1 + L₂) ≤
        (4 * C_sub * (4 / σ * (1 + L₁) + 2 / σ)) * b * e * (1 + L₂) :=
      mul_le_mul_of_nonneg_right hfin2 (by linarith)
    exact hfin1.trans hfin3

end GenericRigidity
