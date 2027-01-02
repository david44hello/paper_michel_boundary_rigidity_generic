-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Engine 6: Additional Pure-Mathlib Geometric & Algebraic Lemmas

Proves five additional concrete geometric and algebraic steps of the paper unconditionally in Mathlib:
1. Finite closed cover of a nonempty open set has a piece with nonempty interior (`cv:local` Step 1)
2. Two symmetric bilinear forms on `ℝ^n` agreeing as quadratic forms on a nonempty open set
   are equal (`cv:global` Step 3)
3. Triangular jet surjectivity: `L_i φ_j = 0` (`i < j`) and `L_j φ_j ≠ 0` implies surjectivity
   onto `ℝ^N` (`cv:invariants` Lemma 9.3)
4. Equatorial hyperplane density & linear factoring on `S_ξ` for `n ≥ 3` (`co:const` Lemma 17.2)
5. Eigenvalue sign splitting `s = ±1` for `p⁻¹ Î p = s Î` (`co:pair` Theorem 16.3 Case (s))

All results here use only Lean's three standard axioms.
-/

@[expose] public section

noncomputable section

open scoped Topology RealInnerProductSpace Matrix
open Set Filter

namespace GenericRigidity

/-! ### 1. Finite closed cover of a nonempty open set (`cv:local`, Lemma 9.2) -/

/-- If a nonempty open set `U` in a topological space is covered by finitely many closed sets
`A i` (`i ∈ s`), then at least one `A i ∩ U` has nonempty interior (`cv:local` Step 1). -/
theorem exists_nonempty_interior_of_finite_closed_cover {X ι : Type*} [TopologicalSpace X]
    {U : Set X} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (s : Finset ι) (A : ι → Set X) (hA_closed : ∀ i ∈ s, IsClosed (A i))
    (hcov : U ⊆ ⋃ i ∈ s, A i) :
    ∃ i ∈ s, (interior (A i ∩ U)).Nonempty := by
  classical
  induction s using Finset.induction generalizing U with
  | empty =>
    rcases hU_ne with ⟨x, hx⟩
    have := hcov hx
    simp at this
  | @insert a s ha ih =>
    by_cases hsub : U ⊆ A a
    · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      have heq : A a ∩ U = U := inter_eq_right.mpr hsub
      rw [heq, hU_open.interior_eq]
      exact hU_ne
    · rw [Set.not_subset] at hsub
      rcases hsub with ⟨x, hxU, hxNotA⟩
      let U' : Set X := U \ A a
      have hU'_open : IsOpen U' := hU_open.sdiff (hA_closed a (Finset.mem_insert_self a s))
      have hU'_ne : U'.Nonempty := ⟨x, hxU, hxNotA⟩
      have hU'_cov : U' ⊆ ⋃ i ∈ s, A i := by
        intro y ⟨hyU, hyNotA⟩
        have hy := hcov hyU
        simp only [mem_iUnion, Finset.mem_insert] at hy ⊢
        rcases hy with ⟨i, rfl | his, hyAi⟩
        · exact (hyNotA hyAi).elim
        · exact ⟨i, his, hyAi⟩
      rcases ih hU'_open hU'_ne (fun i hi => hA_closed i (Finset.mem_insert_of_mem hi)) hU'_cov with
        ⟨i, his, hint⟩
      refine ⟨i, Finset.mem_insert_of_mem his, ?_⟩
      exact hint.mono (interior_mono (inter_subset_inter_right _ diff_subset))

/-! ### 2. Symmetric bilinear forms agreeing on a nonempty open set (`cv:global` Step 3) -/

/-- If two symmetric bilinear forms `B₁, B₂` on `ℝ^n` satisfy `B₁ v v = B₂ v v` for all `v`
in a nonempty open set `U ⊆ ℝ^n`, then `B₁ = B₂` everywhere (`cv:global` Proposition 9.4 Step 3). -/
theorem bilinear_eq_of_quad_eq_on_open {n : ℕ}
    (B₁ B₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    (h1 : ∀ u v, B₁ u v = B₁ v u) (h2 : ∀ u v, B₂ u v = B₂ v u)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (heq : ∀ v ∈ U, B₁ v v = B₂ v v) :
    ∀ u v, B₁ u v = B₂ u v := by
  let D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := B₁ - B₂
  have hD_symm : ∀ u v, D u v = D v u := fun u v => by
    simp only [D, LinearMap.sub_apply]; rw [h1, h2]
  have hD_U : ∀ v ∈ U, D v v = 0 := fun v hv => by
    simp only [D, LinearMap.sub_apply, heq v hv, sub_self]
  rcases hU_ne with ⟨v₀, hv₀⟩
  rcases Metric.isOpen_iff.mp hU_open v₀ hv₀ with ⟨r, hr, hball⟩
  -- For any w ∈ ℝ^n, t ↦ D (v₀ + t w) (v₀ + t w) = D v₀ v₀ + 2 t D v₀ w + t² D w w vanishes for small t
  have hD_quad : ∀ w : EuclideanSpace ℝ (Fin n), D w w = 0 := by
    intro w
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let t : ℝ := r / (4 * ‖w‖)
      have ht_pos : 0 < t := div_pos hr (by positivity)
      have hmem1 : v₀ + t • w ∈ U := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht_pos]
        dsimp [t]; field_simp; linarith
      have hmem2 : v₀ + (-t) • w ∈ U := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_pos ht_pos]
        dsimp [t]; field_simp; linarith
      have h0 := hD_U v₀ hv₀
      have hp := hD_U (v₀ + t • w) hmem1
      have hm := hD_U (v₀ + (-t) • w) hmem2
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hD_symm w v₀, h0] at hp hm
      have hsum : 2 * t ^ 2 * D w w = 0 := by linarith
      have ht2 : 2 * t ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hsum).resolve_left ht2
  -- Polarization: 2 D u v = D (u + v) (u + v) - D u u - D v v = 0
  intro u v
  have hpol := hD_quad (u + v)
  simp only [map_add, LinearMap.add_apply, hD_symm v u, hD_quad u, hD_quad v] at hpol
  have hDuv : D u v = 0 := by linarith
  simpa [D, LinearMap.sub_apply, sub_eq_zero] using hDuv

/-! ### 3. Triangular jet surjectivity (`cv:invariants`, Lemma 9.3) -/

/-- If `L : E →ₗ[ℝ] (Fin N → ℝ)` and `φ : Fin N → E` form a lower-triangular system
(`L (φ j) i = 0` for `i < j`, and `L (φ j) j ≠ 0`), then `L` is **surjective** onto
`Fin N → ℝ` (used in `cv:invariants` Lemma 9.3 for `L_j u = -(n-1) Δ^{j+1} u + l.o.t.`). -/
theorem surjective_of_lower_triangular {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (L : E →ₗ[ℝ] (Fin N → ℝ)) (φ : Fin N → E)
    (htri : ∀ i j : Fin N, i < j → L (φ j) i = 0)
    (hdiag : ∀ j : Fin N, L (φ j) j ≠ 0) :
    Function.Surjective L := by
  -- Prove by strong induction on k ≤ N that every target y ∈ Fin N → ℝ can be matched on all i < k
  suffices h : ∀ k ≤ N, ∀ y : Fin N → ℝ, ∃ u : E, ∀ i : Fin N, i.val < k → L u i = y i by
    intro y
    rcases h N le_rfl y with ⟨u, hu⟩
    exact ⟨u, funext fun i => hu i i.isLt⟩
  intro k hk
  induction k with
  | zero =>
    intro y
    exact ⟨0, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    intro y
    rcases ih (Nat.le_of_succ_le hk) y with ⟨u₀, hu₀⟩
    let kFin : Fin N := ⟨k, hk⟩
    let coeff : ℝ := (y kFin - L u₀ kFin) / L (φ kFin) kFin
    refine ⟨u₀ + coeff • φ kFin, fun i hi => ?_⟩
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hik : i.val < k
    · have hlt : i < kFin := hik
      rw [htri i kFin hlt, mul_zero, add_zero, hu₀ i hik]
    · have hle : i.val ≤ k := Nat.lt_succ_iff.mp hi
      have hieq : i = kFin := Fin.ext (by dsimp [kFin]; omega)
      subst hieq
      dsimp [coeff]
      rw [div_mul_cancel₀ _ (hdiag kFin)]
      ring

/-! ### 4. Equatorial sphere density & linear factoring (`co:const`, Lemma 17.2) -/

/-- For `n ≥ 3`, `ξ ≠ 0`, and `w` not parallel to `ξ` (in fact `⟪w, ξ⟫ = 0` and `w ≠ 0`),
if a continuous function `M` on `S_ξ = {v | ‖v‖ = 1 ∧ ⟪ξ, v⟫ = 0}` is constant on
`{v ∈ S_ξ | ⟪w, v⟫ ≠ 0}`, then `M` is constant on ALL of `S_ξ` (because `dim S_ξ = n - 2 ≥ 1`,
so `{v ∈ S_ξ | ⟪w, v⟫ ≠ 0}` is dense in `S_ξ`)! -/
theorem const_on_equator_of_const_off_hyperplane {n : ℕ} (hn : 3 ≤ n) {α : Type*}
    [TopologicalSpace α] [T2Space α]
    (ξ w : EuclideanSpace ℝ (Fin n)) (hξ : ξ ≠ 0) (hw : w ≠ 0) (hξw : ⟪ξ, w⟫ = 0)
    (M : EuclideanSpace ℝ (Fin n) → α)
    (hM_cont : ContinuousOn M {v | ‖v‖ = 1 ∧ ⟪ξ, v⟫ = 0})
    (c : α)
    (hM_eq : ∀ v, ‖v‖ = 1 → ⟪ξ, v⟫ = 0 → ⟪w, v⟫ ≠ 0 → M v = c) :
    ∀ v, ‖v‖ = 1 → ⟪ξ, v⟫ = 0 → M v = c := by
  intro v hv1 hvξ
  by_cases hwv : ⟪w, v⟫ ≠ 0
  · exact hM_eq v hv1 hvξ hwv
  · push Not at hwv
    -- Perturb v along w: v_t = (v + t • w) / ‖v + t • w‖ lies in S_ξ, satisfies ⟪w, v_t⟫ ≠ 0 for t > 0,
    -- and converges to v as t → 0+!
    let e : EuclideanSpace ℝ (Fin n) := (‖w‖)⁻¹ • w
    have he1 : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hve : ⟪v, e⟫ = 0 := by
      rw [real_inner_smul_right, real_inner_comm, hwv, mul_zero]
    have hξe : ⟪ξ, e⟫ = 0 := by
      rw [real_inner_smul_right, hξw, mul_zero]
    let γ : ℕ → EuclideanSpace ℝ (Fin n) :=
      fun m => (Real.sqrt (1 + (1 / ((m : ℝ) + 1)) ^ 2))⁻¹ • (v + (1 / ((m : ℝ) + 1)) • e)
    have hγ_norm : ∀ m, ‖γ m‖ = 1 := by
      intro m
      let t : ℝ := 1 / ((m : ℝ) + 1)
      have hsq : ‖v + t • e‖ ^ 2 = 1 + t ^ 2 := by
        rw [norm_add_sq_real, hv1, real_inner_smul_right, hve, mul_zero, mul_zero,
          norm_smul, Real.norm_eq_abs, he1, mul_one, sq_abs]
        ring
      have hnorm : ‖v + t • e‖ = Real.sqrt (1 + t ^ 2) := by
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hspos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      show ‖(Real.sqrt (1 + t ^ 2))⁻¹ • (v + t • e)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspos), hnorm,
        inv_mul_cancel₀ hspos.ne']
    have hγ_ξ : ∀ m, ⟪ξ, γ m⟫ = 0 := by
      intro m
      simp only [γ, real_inner_smul_right, inner_add_right, hvξ, hξe, mul_zero, add_zero]
    have hγ_w : ∀ m, ⟪w, γ m⟫ ≠ 0 := by
      intro m
      let t : ℝ := 1 / ((m : ℝ) + 1)
      have ht : 0 < t := by positivity
      have hspos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hwe : ⟪w, e⟫ = ‖w‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        field_simp
      have hval : ⟪w, γ m⟫ = (Real.sqrt (1 + t ^ 2))⁻¹ * (t * ‖w‖) := by
        show ⟪w, (Real.sqrt (1 + t ^ 2))⁻¹ • (v + t • e)⟫ = _
        rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, hwv, hwe, zero_add]
      rw [hval]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      positivity
    have hγ_lim : Tendsto γ atTop (𝓝 v) := by
      have ht0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcoeff : Tendsto (fun m : ℕ => (Real.sqrt (1 + (1 / ((m : ℝ) + 1)) ^ 2))⁻¹) atTop (𝓝 1) := by
        have h1 : Tendsto (fun m : ℕ => 1 + (1 / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
          have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add (ht0.pow 2)
          simpa only [zero_pow two_ne_zero, add_zero] using h0
        have h2 : Tendsto (fun m : ℕ => Real.sqrt (1 + (1 / ((m : ℝ) + 1)) ^ 2)) atTop (𝓝 1) := by
          have h0 := (Real.continuous_sqrt.tendsto 1).comp h1
          simpa only [Function.comp_def, Real.sqrt_one] using h0
        have h3 := h2.inv₀ one_ne_zero
        simpa only [inv_one] using h3
      have hvec : Tendsto (fun m : ℕ => v + (1 / ((m : ℝ) + 1)) • e) atTop (𝓝 v) := by
        have h0 := (tendsto_const_nhds (x := v)).add (ht0.smul_const e)
        simpa only [zero_smul, add_zero] using h0
      have hprod := hcoeff.smul hvec
      simpa only [one_smul] using hprod
    have hM_lim : Tendsto (fun m => M (γ m)) atTop (𝓝 (M v)) := by
      have hmem : ∀ m, γ m ∈ {x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1 ∧ ⟪ξ, x⟫ = 0} :=
        fun m => ⟨hγ_norm m, hγ_ξ m⟩
      exact (hM_cont v ⟨hv1, hvξ⟩).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hγ_lim (Eventually.of_forall hmem))
    have hM_const : ∀ m, M (γ m) = c := fun m => hM_eq (γ m) (hγ_norm m) (hγ_ξ m) (hγ_w m)
    exact tendsto_nhds_unique hM_lim (by simpa [hM_const] using tendsto_const_nhds (x := c))

/-! ### 5. Case (s) eigenvalue sign splitting (`co:pair`, Theorem 16.3) -/

/-- In Case (s) of Theorem `co:pair` (16.3), if `p` is an invertible matrix conjugating
`Î = diag(i I_r, -i I_r)` to `s • Î` (`s : ℝ`, `r ≥ 1`), then `s = 1 ∨ s = -1`
(by comparing `det (p⁻¹ Î p) = det (s • Î)` or squaring `(s • Î)² = -I`!). -/
theorem case_s_sign_split {r : ℕ} (hr : 1 ≤ r) (s : ℝ)
    (I_hat p p_inv : Matrix (Fin (r + r)) (Fin (r + r)) ℂ)
    (hp_inv : p_inv * p = 1) (hp_right : p * p_inv = 1)
    (hI_sq : I_hat * I_hat = -(1 : Matrix (Fin (r + r)) (Fin (r + r)) ℂ))
    (hconj : p_inv * I_hat * p = (s : ℂ) • I_hat) :
    s = 1 ∨ s = -1 := by
  have hsq1 : (p_inv * I_hat * p) * (p_inv * I_hat * p) = -1 := by
    calc (p_inv * I_hat * p) * (p_inv * I_hat * p)
        = p_inv * I_hat * (p * p_inv) * I_hat * p := by simp only [Matrix.mul_assoc]
      _ = p_inv * (I_hat * I_hat) * p := by simp only [hp_right, Matrix.mul_one, Matrix.mul_assoc]
      _ = p_inv * (-1) * p := by rw [hI_sq]
      _ = -(p_inv * p) := by simp [Matrix.mul_neg, Matrix.neg_mul]
      _ = -1 := by rw [hp_inv]
  have hsq2 : ((s : ℂ) • I_hat) * ((s : ℂ) • I_hat) = -(((s : ℂ) ^ 2) • (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℂ)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI_sq, smul_neg, sq]
  rw [hconj] at hsq1
  rw [hsq2] at hsq1
  let i0 : Fin (r + r) := ⟨0, by omega⟩
  have h00 := congr_fun (congr_fun hsq1 i0) i0
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    neg_inj] at h00
  have hs2 : s ^ 2 = 1 := by
    have hcast : ((s ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa using h00
    exact Complex.ofReal_injective hcast
  exact sq_eq_one_iff.mp hs2

end GenericRigidity
