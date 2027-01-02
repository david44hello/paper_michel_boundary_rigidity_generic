-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Engine 3: Nonlinear Interpolation Bootstraps and Cone Contradictions

Proves all three nonlinear bootstrap lemmas and the finite-dimensional sphere
compactness extraction used in the four cone propositions of the paper:
- Part I: Proposition `ci:cone` (5.2) — `‖F‖_{L²} ≤ C(ε + ‖F‖_{C⁶}²) + o(1)‖F‖_{L²}`
- Part II: Proposition `cv:cone` (10.2) — `‖F‖_{L²} ≤ C(ε + ‖F‖_{C⁸}²) + o(1)‖F‖_{L²}`
- Part III: Proposition `cl:cone` (14.3) — `ρ_i ≤ ε_i^{7/8}` from `cl:small` + `cl:slice`
- Part IV: Proposition `co:cone` (18.2) — `ρ_i ≤ ε_i^{3/4}` from `co:slice` + interpolation

All results here are 100% unconditional in Mathlib (Lean's three standard axioms only).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Set Filter

namespace GenericRigidity

/-! ### 1. Finite-dimensional unit-sphere subsequence extraction -/

/-- If `v_i ∈ ℝ^m` are nonzero vectors and `ε_i = ‖v_i‖`, then the normalized vectors
`v_i / ε_i` lie on the compact unit sphere of `ℝ^m`, hence have a convergent
subsequence with limit `η` of norm `1`. -/
theorem exists_subseq_unit_limit {m : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin m))
    (hne : ∀ i, v i ≠ 0) :
    ∃ (η : EuclideanSpace ℝ (Fin m)) (φ : ℕ → ℕ),
      StrictMono φ ∧ ‖η‖ = 1 ∧
      Tendsto (fun i => (‖v (φ i)‖)⁻¹ • v (φ i)) atTop (𝓝 η) := by
  have hmem : ∀ i, (‖v i‖)⁻¹ • v i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    intro i
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne i))]
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    isCompact_sphere 0 1
  rcases hcomp.tendsto_subseq hmem with ⟨η, hη, φ, hφ, hlim⟩
  exact ⟨η, φ, hφ, by simpa [Metric.mem_sphere, dist_zero_right] using hη, hlim⟩

/-! ### 2. Nonlinear bootstrap for Parts I & II (`ci:cone` step 4, `cv:cone` step 4) -/

/-- **Bootstrap I/II (`ci:cone` step 4 and `cv:cone` step 4):**
Suppose `F_i ≥ 0` (`‖F_i‖_{L²}`), `ε_i > 0`, `F_i → 0`, `δ_i → 0`, and for all large `i`:
  `F_i ≤ C * (ε_i + M_i^2) + δ_i * F_i`  and  `M_i ≤ C_int * F_i^{3/4}`.
Then for all large `i`, `F_i ≤ (2 * C) * ε_i` (hence `F_i / ε_i` is bounded!). -/
theorem bootstrap_partI_II {F M ε δ : ℕ → ℝ} {C C_int : ℝ}
    (hC : 0 < C) (hCint : 0 ≤ C_int)
    (hF_nn : ∀ i, 0 ≤ F i) (hM_nn : ∀ i, 0 ≤ M i)
    (hF_zero : Tendsto F atTop (𝓝 0))
    (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hest : ∀ᶠ i in atTop, F i ≤ C * (ε i + (M i) ^ 2) + δ i * F i)
    (hinterp : ∀ᶠ i in atTop, M i ≤ C_int * (F i) ^ ((3 : ℝ) / 4)) :
    ∀ᶠ i in atTop, F i ≤ (2 * C) * ε i := by
  -- Since (F i)^(1/2) → 0 and δ i → 0, eventually C * C_int^2 * (F i)^(1/2) + δ i ≤ 1/2
  have hsqrt : Tendsto (fun i => C * C_int ^ 2 * (F i) ^ ((1 : ℝ) / 2) + δ i) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => (F i) ^ ((1 : ℝ) / 2)) atTop (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / 2))) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0 |>.comp hF_zero
    rw [Real.zero_rpow (by norm_num)] at h1
    simpa using (h1.const_mul (C * C_int ^ 2)).add hδ_zero
  have hsmall : ∀ᶠ i in atTop, C * C_int ^ 2 * (F i) ^ ((1 : ℝ) / 2) + δ i ≤ 1 / 2 :=
    hsqrt.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hest, hinterp, hsmall] with i hi_est hi_int hi_small
  have hM2 : (M i) ^ 2 ≤ C_int ^ 2 * ((F i) ^ ((1 : ℝ) / 2) * F i) := by
    have h1 : (M i) ^ 2 ≤ (C_int * (F i) ^ ((3 : ℝ) / 4)) ^ 2 :=
      pow_le_pow_left₀ (hM_nn i) hi_int 2
    have h2 : ((F i) ^ ((3 : ℝ) / 4)) ^ 2 = (F i) ^ ((1 : ℝ) / 2) * F i := by
      by_cases h0 : F i = 0
      · simp [h0, Real.zero_rpow]
      · have hpos : 0 < F i := lt_of_le_of_ne (hF_nn i) (Ne.symm h0)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add_one h0]
        congr 1; norm_num
    calc (M i) ^ 2 ≤ (C_int * (F i) ^ ((3 : ℝ) / 4)) ^ 2 := h1
      _ = C_int ^ 2 * ((F i) ^ ((3 : ℝ) / 4)) ^ 2 := by ring
      _ = C_int ^ 2 * ((F i) ^ ((1 : ℝ) / 2) * F i) := by rw [h2]
  have hcomb : F i ≤ C * ε i + (C * C_int ^ 2 * (F i) ^ ((1 : ℝ) / 2) + δ i) * F i := by
    have := mul_le_mul_of_nonneg_left hM2 hC.le
    linarith
  have hhalf : (C * C_int ^ 2 * (F i) ^ ((1 : ℝ) / 2) + δ i) * F i ≤ (1 / 2) * F i :=
    mul_le_mul_of_nonneg_right hi_small (hF_nn i)
  linarith

/-! ### 3. Nonlinear bootstrap for Part III (`cl:cone` claim `ρ_i ≤ ε_i^(7/8)`) -/

/-- **Bootstrap III (`cl:cone`, Proposition 14.3):**
Suppose `ρ_i ≥ 0`, `ε_i > 0`, `ρ_i → 0`, and whenever `ρ_i > ε_i^(7/8)` we have
  `n_i ≤ C₁ * ρ_i^(25/24)`  and  `ρ_i ≤ C₂ * n_i^(1 - θ)`
for some fixed `θ ∈ (0, 1/25)` (e.g. `θ = 1/100` so `(25/24) * (1 - θ) > 1`).
Then eventually `ρ_i ≤ ε_i^(7/8)`. -/
theorem bootstrap_partIII {ρ ε n : ℕ → ℝ} {C₁ C₂ θ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 25)
    (hρ_nn : ∀ i, 0 ≤ ρ i) (hε_nn : ∀ i, 0 ≤ ε i) (hn_nn : ∀ i, 0 ≤ n i)
    (hρ_zero : Tendsto ρ atTop (𝓝 0))
    (hslice : ∀ᶠ i in atTop, ε i ^ ((7 : ℝ) / 8) < ρ i → n i ≤ C₁ * (ρ i) ^ ((25 : ℝ) / 24))
    (hinterp : ∀ᶠ i in atTop, ρ i ≤ C₂ * (n i) ^ (1 - θ)) :
    ∀ᶠ i in atTop, ρ i ≤ ε i ^ ((7 : ℝ) / 8) := by
  let α : ℝ := (25 : ℝ) / 24 * (1 - θ) - 1
  have hα : 0 < α := by dsimp [α]; linarith
  have hCtot_pos : 0 < C₂ * C₁ ^ (1 - θ) := mul_pos hC₂ (Real.rpow_pos_of_pos hC₁ _)
  have hpow_zero : Tendsto (fun i => (C₂ * C₁ ^ (1 - θ)) * (ρ i) ^ α) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => (ρ i) ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) :=
      (Real.continuous_rpow_const hα.le).tendsto 0 |>.comp hρ_zero
    rw [Real.zero_rpow hα.ne'] at h1
    simpa using h1.const_mul (C₂ * C₁ ^ (1 - θ))
  have hlt1 : ∀ᶠ i in atTop, (C₂ * C₁ ^ (1 - θ)) * (ρ i) ^ α < 1 :=
    hpow_zero.eventually (Iio_mem_nhds one_pos)
  filter_upwards [hslice, hinterp, hlt1] with i hi_sl hi_int hi_lt
  by_contra hnot
  push Not at hnot
  have hρ_pos : 0 < ρ i := lt_of_le_of_lt (Real.rpow_nonneg (hε_nn i) _) hnot
  have h1mθ : 0 ≤ 1 - θ := by linarith
  have hni : n i ≤ C₁ * (ρ i) ^ ((25 : ℝ) / 24) := hi_sl hnot
  have hbound : ρ i ≤ (C₂ * C₁ ^ (1 - θ)) * (ρ i) ^ ((25 : ℝ) / 24 * (1 - θ)) := by
    calc ρ i ≤ C₂ * (n i) ^ (1 - θ) := hi_int
      _ ≤ C₂ * (C₁ * (ρ i) ^ ((25 : ℝ) / 24)) ^ (1 - θ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hn_nn i) hni h1mθ) hC₂.le
      _ = C₂ * (C₁ ^ (1 - θ) * ((ρ i) ^ ((25 : ℝ) / 24)) ^ (1 - θ)) := by
          rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg hρ_pos.le _)]
      _ = (C₂ * C₁ ^ (1 - θ)) * (ρ i) ^ ((25 : ℝ) / 24 * (1 - θ)) := by
          rw [← Real.rpow_mul hρ_pos.le]; ring
  have hsplit : (ρ i) ^ ((25 : ℝ) / 24 * (1 - θ)) = (ρ i) ^ α * ρ i := by
    rw [← Real.rpow_add_one hρ_pos.ne']
    congr 1; dsimp [α]; ring
  rw [hsplit] at hbound
  have hle1 : ρ i ≤ ((C₂ * C₁ ^ (1 - θ)) * (ρ i) ^ α) * ρ i := by linarith
  have hlt : ((C₂ * C₁ ^ (1 - θ)) * (ρ i) ^ α) * ρ i < 1 * ρ i :=
    mul_lt_mul_of_pos_right hi_lt hρ_pos
  linarith

/-! ### 4. Nonlinear bootstrap for Part IV (`co:cone` claim `ρ_i ≤ ε_i^(3/4)`) -/

/-- **Bootstrap IV (`co:cone`, Proposition 18.2):**
Suppose `ρ_i ≥ 0`, `ε_i ≥ 0`, `ρ_i → 0`, and eventually:
  `n_i ≤ C₁ * (ε_i + ρ_i^2)`  and  `ρ_i ≤ C₂ * n_i^(7/8)`.
Then eventually `ρ_i ≤ ε_i^(3/4)` (so `ρ_i^2 ≤ ε_i^(3/2)` and `n_i ≤ 2 C₁ ε_i`). -/
theorem bootstrap_partIV {ρ ε n : ℕ → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hρ_nn : ∀ i, 0 ≤ ρ i) (hε_nn : ∀ i, 0 ≤ ε i) (hn_nn : ∀ i, 0 ≤ n i)
    (hρ_zero : Tendsto ρ atTop (𝓝 0))
    (hslice : ∀ᶠ i in atTop, n i ≤ C₁ * (ε i + (ρ i) ^ 2))
    (hinterp : ∀ᶠ i in atTop, ρ i ≤ C₂ * (n i) ^ ((7 : ℝ) / 8)) :
    ∀ᶠ i in atTop, ρ i ≤ (ε i) ^ ((3 : ℝ) / 4) := by
  have hCtot_pos : 0 < C₂ * (2 * C₁) ^ ((7 : ℝ) / 8) :=
    mul_pos hC₂ (Real.rpow_pos_of_pos (by positivity) _)
  have hpow_zero : Tendsto (fun i => (C₂ * (2 * C₁) ^ ((7 : ℝ) / 8)) * (ρ i) ^ ((1 : ℝ) / 6))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => (ρ i) ^ ((1 : ℝ) / 6)) atTop (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / 6))) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 6)).tendsto 0 |>.comp hρ_zero
    rw [Real.zero_rpow (by norm_num)] at h1
    simpa using h1.const_mul (C₂ * (2 * C₁) ^ ((7 : ℝ) / 8))
  have hlt1 : ∀ᶠ i in atTop, (C₂ * (2 * C₁) ^ ((7 : ℝ) / 8)) * (ρ i) ^ ((1 : ℝ) / 6) < 1 :=
    hpow_zero.eventually (Iio_mem_nhds one_pos)
  have hρ_le1 : ∀ᶠ i in atTop, ρ i ≤ 1 :=
    hρ_zero.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hslice, hinterp, hlt1, hρ_le1] with i hi_sl hi_int hi_lt hi_le1
  by_contra hnot
  push Not at hnot
  have hρ_pos : 0 < ρ i := lt_of_le_of_lt (Real.rpow_nonneg (hε_nn i) _) hnot
  -- From ε_i^(3/4) < ρ_i, raising to power 4/3 gives ε_i < ρ_i^(4/3)
  have hε_lt : ε i ≤ (ρ i) ^ ((4 : ℝ) / 3) := by
    have h1 : ((ε i) ^ ((3 : ℝ) / 4)) ^ ((4 : ℝ) / 3) ≤ (ρ i) ^ ((4 : ℝ) / 3) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (hε_nn i) _) hnot.le (by norm_num)
    rw [← Real.rpow_mul (hε_nn i)] at h1
    norm_num at h1
    exact h1
  -- Since ρ_i ≤ 1, ρ_i^2 ≤ ρ_i^(4/3)
  have hρ2_le : (ρ i) ^ 2 ≤ (ρ i) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hρ_pos hi_le1 (by norm_num)
  have hni : n i ≤ (2 * C₁) * (ρ i) ^ ((4 : ℝ) / 3) := by
    calc n i ≤ C₁ * (ε i + (ρ i) ^ 2) := hi_sl
      _ ≤ C₁ * ((ρ i) ^ ((4 : ℝ) / 3) + (ρ i) ^ ((4 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (add_le_add hε_lt hρ2_le) hC₁.le
      _ = (2 * C₁) * (ρ i) ^ ((4 : ℝ) / 3) := by ring
  have hbound : ρ i ≤ (C₂ * (2 * C₁) ^ ((7 : ℝ) / 8)) * (ρ i) ^ ((7 : ℝ) / 6) := by
    calc ρ i ≤ C₂ * (n i) ^ ((7 : ℝ) / 8) := hi_int
      _ ≤ C₂ * ((2 * C₁) * (ρ i) ^ ((4 : ℝ) / 3)) ^ ((7 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hn_nn i) hni (by norm_num)) hC₂.le
      _ = C₂ * ((2 * C₁) ^ ((7 : ℝ) / 8) * ((ρ i) ^ ((4 : ℝ) / 3)) ^ ((7 : ℝ) / 8)) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ_pos.le _)]
      _ = (C₂ * (2 * C₁) ^ ((7 : ℝ) / 8)) * (ρ i) ^ ((7 : ℝ) / 6) := by
          rw [← Real.rpow_mul hρ_pos.le]; norm_num; ring
  have hsplit : (ρ i) ^ ((7 : ℝ) / 6) = (ρ i) ^ ((1 : ℝ) / 6) * ρ i := by
    rw [← Real.rpow_add_one hρ_pos.ne']
    congr 1; norm_num
  rw [hsplit] at hbound
  have hlt : ((C₂ * (2 * C₁) ^ ((7 : ℝ) / 8)) * (ρ i) ^ ((1 : ℝ) / 6)) * ρ i < 1 * ρ i :=
    mul_lt_mul_of_pos_right hi_lt hρ_pos
  linarith

end GenericRigidity
