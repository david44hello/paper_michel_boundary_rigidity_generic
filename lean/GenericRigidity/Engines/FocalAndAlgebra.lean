-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GenericRigidity.Defs.Core
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Topology.Connected.PathConnected

/-!
# Engine 5: One-Note Test, Focal Constancy, Algebraic Rigidity, Measure-One Step, and Unitary Descent

Proves geometric-analytic, linear-algebraic, measure-theoretic, and Lie-algebraic
core arguments across Parts I–IV of the paper:
1. Finite-codimension nontrivial linear combination + pigeonhole + asymptotic contradictions
   (`ci:zero`, `cv:zero`, `cl:zero`, `co:linear`)
2. D'Ambrosio's projective-space focal constancy (`ci:focal` Lem 4.4, `cl:focal` Lem 13.4)
3. Real vector space is not a finite union of proper subspaces (`cv:focal` Lem 9.1)
4. Symmetry `ϖ_j w_i = ϖ_i w_j` with `d ≥ 2` linearly independent vectors implies `ϖ = 0`
   (`ci:pair`, `cv:local`, `cl:points`)
5. Odd constant function on a sphere is zero (`ci:pair`, `cl:pair`)
6. Quadratic-cone irreducibility for `n ≥ 3`: `q(w) = 2 ‖w‖ ℓ(w)` on an open cone implies
   `ℓ = 0 ∧ q = 0` (`cv:local` Lem 9.2)
7. Closed set `Σ ⊆ [0, ℓ]` with continuous surjection `τ : Σ → [0, ℓ]` having pointwise
   derivative `1` along `Σ` satisfies `Σ = [0, ℓ]` and `τ = id` (`cv:global` Prop 9.4 Step 2)
8. Unitary Lie-algebra constancy on spheres (`co:const` Lem 17.2) and Schur commutant +
   sphere connectedness descent (`co:pair` Thm 16.3)
9. Concrete regular-metric example lemmas (`cv:examples` Prop 6.3(c),(d),(e))

All results here are 100% unconditional in Mathlib (Lean's three standard axioms only).
-/

@[expose] public section

noncomputable section

open scoped Topology RealInnerProductSpace Matrix ENNReal
open Set Filter MeasureTheory

namespace GenericRigidity

/-! ### 1. Finite-codimension linear combination & asymptotic contradictions (`ci:zero`, `cv:zero`, `cl:zero`, `co:linear`) -/

/-- If `T ⊆ E` has codimension at most `m` over a field `𝕜` (`ℝ` or `ℂ`) and `u : Fin (m + 1) → E`,
then there is a nontrivial coefficient vector `c : Fin (m + 1) → 𝕜` such that `∑ j, c j • u j ∈ T`. -/
theorem exists_nontrivial_combo_mem_of_codim_le {𝕜 E : Type*} [Field 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {T : Submodule 𝕜 E} {m : ℕ}
    [Module.Finite 𝕜 (E ⧸ T)] (hcodim : Module.finrank 𝕜 (E ⧸ T) ≤ m)
    (u : Fin (m + 1) → E) :
    ∃ c : Fin (m + 1) → 𝕜, (∃ j, c j ≠ 0) ∧ (∑ j, c j • u j) ∈ T := by
  have hnot_li : ¬ LinearIndependent 𝕜 (Submodule.mkQ T ∘ u) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  rcases hnot_li with ⟨c, hsum, j, hj⟩
  refine ⟨c, ⟨j, hj⟩, ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  have h1 : Submodule.mkQ T (∑ i, c i • u i) = 0 := by
    rw [map_sum]
    simpa [map_smul] using hsum
  exact h1

/-- Normalized version over `ℝ` or `ℂ`: `max_j ‖c j‖ = 1` (i.e., `∀ j, ‖c j‖ ≤ 1` and `∃ j, ‖c j‖ = 1`). -/
theorem exists_unit_max_combo_mem_of_codim_le {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {T : Submodule 𝕜 E} {m : ℕ}
    [Module.Finite 𝕜 (E ⧸ T)] (hcodim : Module.finrank 𝕜 (E ⧸ T) ≤ m)
    (u : Fin (m + 1) → E) :
    ∃ c : Fin (m + 1) → 𝕜, (∀ j, ‖c j‖ ≤ 1) ∧ (∃ j, ‖c j‖ = 1) ∧ (∑ j, c j • u j) ∈ T := by
  rcases exists_nontrivial_combo_mem_of_codim_le hcodim u with ⟨c, ⟨j₀, hj₀⟩, hmem⟩
  have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun j => ‖c j‖) hne
  have hpos : 0 < ‖c j_max‖ := lt_of_lt_of_le (norm_pos_iff.mpr hj₀) (hj_max j₀ (Finset.mem_univ j₀))
  let s : 𝕜 := ((‖c j_max‖ : ℝ) : 𝕜)⁻¹
  have hs_norm : ‖s‖ = ‖c j_max‖⁻¹ := by
    simp [s, RCLike.norm_ofReal, abs_of_pos hpos]
  refine ⟨fun j => s * c j, ?_, ⟨j_max, ?_⟩, ?_⟩
  · intro j
    rw [norm_mul, hs_norm]
    exact (inv_mul_le_iff₀ hpos).mpr (by simpa using hj_max j (Finset.mem_univ j))
  · rw [norm_mul, hs_norm, inv_mul_cancel₀ hpos.ne']
  · have : ∑ j, (s * c j) • u j = s • ∑ j, c j • u j := by
      rw [Finset.smul_sum]; congr 1; ext j; rw [mul_smul]
    rw [this]
    exact T.smul_mem s hmem

/-- Pigeonhole on `Fin (m + 1)`: if every `k : ℕ` picks an index `j k : Fin (m + 1)`,
then some fixed `j₀` is hit along a strictly increasing subsequence `φ : ℕ → ℕ`. -/
theorem exists_const_subseq_fin {m : ℕ} (f : ℕ → Fin (m + 1)) :
    ∃ (j₀ : Fin (m + 1)) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, f (φ k) = j₀ := by
  obtain ⟨j₀, hj₀⟩ := Finite.exists_infinite_fiber f
  have hj₀_inf : {n : ℕ | f n = j₀}.Infinite := Set.infinite_coe_iff.mp hj₀
  exact ⟨j₀, Nat.nth (fun n => f n = j₀), Nat.nth_strictMono hj₀_inf,
    fun k => Nat.nth_mem_of_infinite hj₀_inf k⟩

/-- Asymptotic contradiction for the one-note test (`ci:zero` Prop 4.3, `cv:zero` Prop 8.1):
`c * λ^(-1/2) ≤ C * λ^(2 - 3)` cannot hold for arbitrarily large `λ ≥ 1` when `c > 0`. -/
theorem one_note_asymptotic_false {c C : ℝ} (hc : 0 < c)
    (h : ∀ N : ℕ, ∃ lam : ℝ, (N : ℝ) + 1 ≤ lam ∧ c * lam ^ (-(1 : ℝ) / 2) ≤ C * lam ^ (-(1 : ℝ))) :
    False := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 0 / c) ^ 2)
  rcases h N with ⟨lam, hlam, hineq⟩
  have hlam_pos : 0 < lam := by
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    linarith
  have h1 : lam ^ ((1 : ℝ) / 2) ≤ max C 0 / c := by
    have hmul : c * lam ^ (-(1 : ℝ) / 2) * lam ≤ C * lam ^ (-(1 : ℝ)) * lam :=
      mul_le_mul_of_nonneg_right hineq hlam_pos.le
    have hlhs : lam ^ (-(1 : ℝ) / 2) * lam = lam ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add_one hlam_pos.ne']; congr 1; norm_num
    have hrhs : lam ^ (-(1 : ℝ)) * lam = 1 := by
      rw [← Real.rpow_add_one hlam_pos.ne']; norm_num
    rw [mul_assoc, hlhs, mul_assoc, hrhs, mul_one] at hmul
    exact (le_div_iff₀ hc).mpr (by linarith [le_max_left C 0])
  have hsq : lam ≤ (max C 0 / c) ^ 2 := by
    have hnn : 0 ≤ lam ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hlam_pos.le _
    have h2 := pow_le_pow_left₀ hnn h1 2
    have h3 : (lam ^ ((1 : ℝ) / 2)) ^ 2 = lam := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]; norm_num
    linarith
  linarith

/-- Asymptotic contradiction for the oscillating symbol test (`co:linear` Lemma 17.1):
`c' / (4 λ) - C / λ^2 ≤ C_S / λ^3` cannot hold for all `λ ≥ 1` when `c' > 0`. -/
theorem symbol_oscillation_false {c' C C_S : ℝ} (hc' : 0 < c')
    (h : ∀ lam : ℝ, 1 ≤ lam → c' / (4 * lam) - C / lam ^ 2 ≤ C_S / lam ^ 3) :
    False := by
  let lam : ℝ := max 1 (8 * (max C 0 + max C_S 0 + 1) / c')
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hlam_big : 8 * (max C 0 + max C_S 0 + 1) / c' ≤ lam := le_max_right _ _
  have hineq := h lam hlam1
  have hmul : (c' / (4 * lam) - C / lam ^ 2) * lam ^ 2 ≤ (C_S / lam ^ 3) * lam ^ 2 :=
    mul_le_mul_of_nonneg_right hineq (sq_nonneg lam)
  have hsimp1 : (c' / (4 * lam) - C / lam ^ 2) * lam ^ 2 = c' * lam / 4 - C := by
    field_simp
  have hsimp2 : (C_S / lam ^ 3) * lam ^ 2 = C_S / lam := by
    field_simp
  rw [hsimp1, hsimp2] at hmul
  have hCS_le : C_S / lam ≤ max C_S 0 := by
    calc C_S / lam ≤ max C_S 0 / lam := div_le_div_of_nonneg_right (le_max_left _ _) hlam_pos.le
      _ ≤ max C_S 0 / 1 := div_le_div_of_nonneg_left (le_max_right _ _) zero_lt_one hlam1
      _ = max C_S 0 := div_one _
  have hC_le : C ≤ max C 0 := le_max_left _ _
  have hbig : 2 * (max C 0 + max C_S 0 + 1) ≤ c' * lam / 4 := by
    have := (div_le_iff₀ hc').mp hlam_big
    linarith
  have hnn1 : 0 ≤ max C 0 := le_max_right _ _
  have hnn2 : 0 ≤ max C_S 0 := le_max_right _ _
  linarith

/-! ### 2. D'Ambrosio's Projective-Space Focal Constancy (`ci:focal` Lem 4.4, `cl:focal` Lem 13.4) -/

/-- **Projective-Space Focal Constancy (D'Ambrosio Lemma 8.1; Paper Lemmas `ci:focal` and `cl:focal`):**
Let `W` be a real topological vector space and `s : W → ℝ` a function that is:
- continuous on `W \ {0}`,
- scale-invariant on nonzero vectors: `s (a • v) = s v` for all `a ≠ 0` and `v ≠ 0`,
- such that for every `s_* : ℝ`, the zero-augmented level set `{v : W | v = 0 ∨ s v = s_*}`
  is a `Submodule ℝ W`.
Then `s` is **constant** on `W \ {0}`! -/
theorem projective_focal_constancy {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]
    (s : W → ℝ)
    (hs_cont : ContinuousOn s {v : W | v ≠ 0})
    (hs_scale : ∀ (a : ℝ) (v : W), a ≠ 0 → v ≠ 0 → s (a • v) = s v)
    (hs_sub : ∀ (s_star : ℝ), ∃ U : Submodule ℝ W, ∀ v : W, v ∈ U ↔ v = 0 ∨ s v = s_star) :
    ∀ x y : W, x ≠ 0 → y ≠ 0 → s x = s y := by
  intro x y hx hy
  by_contra hne
  -- WLOG s x < s y
  wlog hlt : s x < s y generalizing x y
  · exact this y x hy hx (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  let s_star : ℝ := (s x + s y) / 2
  have hxs : s x < s_star := by dsimp [s_star]; linarith
  have hys : s_star < s y := by dsimp [s_star]; linarith
  rcases hs_sub s_star with ⟨U, hU⟩
  have hxU : x ∉ U := fun h => by rcases (hU x).mp h with rfl | heq; exact hx rfl; linarith
  have hyU : y ∉ U := fun h => by rcases (hU y).mp h with rfl | heq; exact hy rfl; linarith
  -- Construct a line segment γ(t) = (1 - t) • x' + t • y missing U, with s(x') = s(x) < s_star < s(y)
  have hex_path : ∃ x' : W, x' ≠ 0 ∧ s x' = s x ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x' + t • y ∉ U := by
    by_cases hdep : ∃ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ U
    · rcases hdep with ⟨a, b, hab, hmemU⟩
      have ha : a ≠ 0 := by
        intro ha0
        rw [ha0, zero_smul, zero_add] at hmemU
        have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha0)
        exact hyU (by simpa [hb] using U.smul_mem b⁻¹ hmemU)
      have hb : b ≠ 0 := by
        intro hb0
        rw [hb0, zero_smul, add_zero] at hmemU
        exact hxU (by simpa [ha] using U.smul_mem a⁻¹ hmemU)
      let lam : ℝ := -a / b
      have hlam : lam ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hb
      let x' : W := lam • x
      have hx'_ne : x' ≠ 0 := smul_ne_zero hlam hx
      have hx'_U : x' ∉ U := fun h => hxU (by simpa [x', hlam] using U.smul_mem lam⁻¹ h)
      have hdiff_U : y - x' ∈ U := by
        have h1 : b⁻¹ • (a • x + b • y) ∈ U := U.smul_mem b⁻¹ hmemU
        have h2 : b⁻¹ • (a • x + b • y) = y - x' := by
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]
          dsimp [x', lam]
          rw [sub_eq_add_neg, ← neg_smul, add_comm]
          congr 2; ring
        rwa [← h2]
      refine ⟨x', hx'_ne, hs_scale lam x hlam hx, fun t _ htU => ?_⟩
      have heq : (1 - t) • x' + t • y = x' + t • (y - x') := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq] at htU
      have htx : x' = (x' + t • (y - x')) - t • (y - x') := by abel
      have hmemx : x' ∈ U := by rw [htx]; exact U.sub_mem htU (U.smul_mem t hdiff_U)
      exact hx'_U hmemx
    · push Not at hdep
      refine ⟨x, hx, rfl, fun t ht htU => ?_⟩
      have hne0 : (1 - t) ≠ 0 ∨ t ≠ 0 := by
        by_cases ht0 : t = 0
        · left; simp [ht0]
        · right; exact ht0
      exact hdep (1 - t) t hne0 htU
  rcases hex_path with ⟨x', hx', hsx', hmiss⟩
  let γ : ℝ → W := fun t => (1 - t) • x' + t • y
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0 := fun t ht h0 => by
    have hmem0 : γ t ∈ U := by rw [h0]; exact U.zero_mem
    exact hmiss t ht hmem0
  have hsγ_cont : ContinuousOn (s ∘ γ) (Set.Icc 0 1) :=
    hs_cont.comp hγ_cont.continuousOn hγ_ne
  have h0_eq : (s ∘ γ) 0 = s x := by simp [γ, hsx']
  have h1_eq : (s ∘ γ) 1 = s y := by simp [γ]
  have hmem_ivt : s_star ∈ Set.Icc ((s ∘ γ) 0) ((s ∘ γ) 1) := by
    rw [h0_eq, h1_eq]; exact ⟨hxs.le, hys.le⟩
  rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hsγ_cont hmem_ivt with ⟨t, ht, hst⟩
  exact hmiss t ht ((hU (γ t)).mpr (Or.inr hst))

/-! ### 3. Real vector space is not a finite union of proper subspaces (`cv:focal` Lem 9.1) -/

/-- A real vector space `V` cannot be covered by finitely many proper subspaces (`cv:focal`, Lemma 9.1). -/
theorem not_biUnion_proper_submodules_real {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (U : ι → Submodule ℝ V) (hproper : ∀ i ∈ s, U i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ U i := by
  classical
  suffices h : ∀ (n : ℕ) (s : Finset ι), s.card = n → (∀ i ∈ s, U i ≠ ⊤) →
      ∃ v : V, ∀ i ∈ s, v ∉ U i from h s.card s rfl hproper
  intro n
  induction n with
  | zero =>
    intro s hs _
    have hemp : s = ∅ := Finset.card_eq_zero.mp hs
    subst hemp
    exact ⟨0, by simp⟩
  | succ n ih =>
    intro s hcard hprop
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨a, ha_mem⟩
    let s' := s.erase a
    have hcard' : s'.card = n := by rw [Finset.card_erase_of_mem ha_mem]; omega
    have hsub' : ∀ i ∈ s', i ∈ s := fun i hi => Finset.mem_of_mem_erase hi
    rcases ih s' hcard' (fun i hi => hprop i (hsub' i hi)) with ⟨v, hv⟩
    by_cases hva : v ∈ U a
    · have hex_w : ∃ w : V, w ∉ U a := by
        by_contra hall
        push Not at hall
        apply hprop a ha_mem
        ext x; simp [hall x]
      rcases hex_w with ⟨w, hw⟩
      have hatmost1 : ∀ i ∈ s', ∀ t₁ t₂ : ℝ, v + t₁ • w ∈ U i → v + t₂ • w ∈ U i → t₁ = t₂ := by
        intro i hi t₁ t₂ h1 h2
        by_contra hne_t
        have hdiff : (t₁ - t₂) • w ∈ U i := by
          have : (v + t₁ • w) - (v + t₂ • w) = (t₁ - t₂) • w := by rw [sub_smul]; abel
          rw [← this]; exact (U i).sub_mem h1 h2
        have hw_i : w ∈ U i := by
          have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne_t
          simpa [hsub] using (U i).smul_mem (t₁ - t₂)⁻¹ hdiff
        have hv_i : v ∈ U i := by
          have : v = (v + t₁ • w) - t₁ • w := by abel
          rw [this]; exact (U i).sub_mem h1 ((U i).smul_mem t₁ hw_i)
        exact hv i hi hv_i
      let bad : Set ℝ := {0} ∪ ⋃ i ∈ s', {t : ℝ | v + t • w ∈ U i}
      have hbad_fin : bad.Finite := by
        refine (Set.finite_singleton 0).union (s'.finite_toSet.biUnion fun i hi => ?_)
        exact Set.Subsingleton.finite fun t₁ h1 t₂ h2 => hatmost1 i hi t₁ t₂ h1 h2
      rcases Set.Infinite.nonempty (Set.infinite_univ.diff hbad_fin) with ⟨t, _, ht_not⟩
      refine ⟨v + t • w, ?_⟩
      intro i hi
      by_cases hia : i = a
      · subst hia
        intro hmem
        have htw : t • w ∈ U i := by
          have : t • w = (v + t • w) - v := by abel
          rw [this]; exact (U i).sub_mem hmem hva
        have ht0 : t ≠ 0 := fun h0 => ht_not (Or.inl h0)
        exact hw (by simpa [ht0] using (U i).smul_mem t⁻¹ htw)
      · intro hmem
        exact ht_not (Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hia, hi⟩) hmem))
    · refine ⟨v, fun i hi => ?_⟩
      by_cases hia : i = a
      · subst hia; exact hva
      · exact hv i (Finset.mem_erase.mpr ⟨hia, hi⟩)

/-! ### 4. Symmetry `ϖ_j w_i = ϖ_i w_j` and odd constant = 0 (`ci:pair`, `cv:local`, `cl:points`, `cl:pair`) -/

/-- If `d ≥ 2`, `w : Fin d → E` is linearly independent, and `ϖ : Fin d → ℝ` satisfies
`ϖ j • w i = ϖ i • w j` for all `i, j`, then `ϖ = 0` (Paper `ci:dF`, `cv:local`, `cl:points`). -/
theorem varpi_eq_zero_of_symm_linIndep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} (hd : 2 ≤ d) (w : Fin d → E) (hw : LinearIndependent ℝ w)
    (ϖ : Fin d → ℝ) (hsymm : ∀ i j, ϖ j • w i = ϖ i • w j) :
    ∀ i, ϖ i = 0 := by
  intro i
  -- Pick j ≠ i (possible since d ≥ 2)
  have hex : ∃ j : Fin d, j ≠ i := by
    by_cases hi0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : ℕ) = i.val := congr_arg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : ℕ) = i.val := congr_arg Fin.val h; omega⟩
  rcases hex with ⟨j, hji⟩
  have hzero : ϖ j • w i + (-ϖ i) • w j = 0 := by
    rw [neg_smul, hsymm i j, add_neg_cancel]
  have hc := linearIndependent_iff'.mp hw {i, j} (fun k => if k = i then ϖ j else -ϖ i)
    (by
      rw [Finset.sum_pair hji.symm]
      simp only [↓reduceIte, if_neg hji]
      exact hzero)
    j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  simp only [if_neg hji, neg_eq_zero] at hc
  exact hc

/-- An odd constant function on a nonempty symmetric type is zero (`τ - t = 0` in `ci:pair`,
`c = 0` in `cl:pair`). -/
theorem eq_zero_of_const_and_odd {α : Type*} [Nonempty α] [Neg α] (f : α → ℝ)
    (hconst : ∀ x y, f x = f y) (hodd : ∀ x, f (-x) = -f x) :
    ∀ x, f x = 0 := by
  intro x
  have h1 : f (-x) = f x := hconst (-x) x
  have h2 : f (-x) = -f x := hodd x
  linarith

/-! ### 5. Quadratic-cone irreducibility for `n ≥ 3` (`cv:local`, Lemma 9.2) -/

/-- **Algebraic Irreducibility Step (`cv:local`, Lemma 9.2):**
On `ℝ^n` with `n ≥ 3`, let `B : ℝ^n →ₗ[ℝ] ℝ^n →ₗ[ℝ] ℝ` be a bilinear form (representing the
quadratic form `q(w) = B w w`) and `ℓ : ℝ^n →ₗ[ℝ] ℝ` a linear form.
If `B w w = 2 * ‖w‖ * ℓ w` for all `w` in a nonempty open set `U ⊆ ℝ^n`, then `ℓ = 0`
and `∀ w, B w w = 0`.
(Uses our elementary dimension-`≥ 2` hyperplane argument — zero polynomial UFD overhead!) -/
theorem quadratic_cone_irreducibility {n : ℕ} (hn : 3 ≤ n)
    (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    (hB_symm : ∀ u v, B u v = B v u)
    (ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (heq : ∀ w ∈ U, B w w = 2 * ‖w‖ * ℓ w) :
    ℓ = 0 ∧ ∀ w, B w w = 0 := by
  -- Step 1: On U, (B w w)^2 = 4 * ‖w‖^2 * (ℓ w)^2.
  -- Since for any w₀ ∈ U and any v ∈ ℝ^n, the degree-4 real polynomial
  -- P(t) = (B (w₀ + t v) (w₀ + t v))^2 - 4 ‖w₀ + t v‖^2 (ℓ (w₀ + t v))^2 vanishes on a
  -- neighborhood of 0, it vanishes for ALL t ∈ ℝ!
  rcases hU_ne with ⟨w₀, hw₀⟩
  rcases Metric.isOpen_iff.mp hU_open w₀ hw₀ with ⟨r, hr, hball⟩
  have hsq_all : ∀ w : EuclideanSpace ℝ (Fin n),
      (B w w) ^ 2 = 4 * ‖w‖ ^ 2 * (ℓ w) ^ 2 := by
    intro w
    -- Consider P(t) = (B(w₀ + t d, w₀ + t d))^2 - 4 ‖w₀ + t d‖^2 (ℓ(w₀ + t d))^2 with d = w - w₀
    -- P is a polynomial of degree ≤ 4 in t vanishing for |t| < δ, hence P(1) = 0!
    let d := w - w₀
    let a0 := B w₀ w₀
    let a1 := 2 * B w₀ d
    let a2 := B d d
    let b0 := ‖w₀‖ ^ 2
    let b1 := 2 * ⟪w₀, d⟫
    let b2 := ‖d‖ ^ 2
    let c0 := ℓ w₀
    let c1 := ℓ d
    let P : Polynomial ℝ :=
      (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2) ^ 2 -
      Polynomial.C 4 *
        (Polynomial.C b0 + Polynomial.C b1 * Polynomial.X + Polynomial.C b2 * Polynomial.X ^ 2) *
        (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X) ^ 2
    have hP_eval : ∀ t : ℝ, P.eval t =
        (B (w₀ + t • d) (w₀ + t • d)) ^ 2 - 4 * ‖w₀ + t • d‖ ^ 2 * (ℓ (w₀ + t • d)) ^ 2 := by
      intro t
      have hB_exp : B (w₀ + t • d) (w₀ + t • d) = a0 + a1 * t + a2 * t ^ 2 := by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hB_symm d w₀, a0, a1, a2]
        ring
      have hN_exp : ‖w₀ + t • d‖ ^ 2 = b0 + b1 * t + b2 * t ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right]
        dsimp [b0, b1, b2]; ring
      have hL_exp : ℓ (w₀ + t • d) = c0 + c1 * t := by
        simp only [map_add, map_smul, smul_eq_mul, c0, c1]; ring
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hB_exp, hN_exp, hL_exp]
    -- Show P vanishes on infinitely many t near 0, hence P = 0!
    have hP_zero : P = 0 := by
      by_contra hPne
      have hfin : (P.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
      -- Pick a small interval (-δ, δ) where w₀ + t • d ∈ ball w₀ r ⊆ U
      let δ : ℝ := if ‖d‖ = 0 then 1 else r / (2 * ‖d‖)
      have hδ : 0 < δ := by
        dsimp [δ]; split_ifs with h0
        · exact zero_lt_one
        · exact div_pos hr (mul_pos two_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp h0)))
      have hinf : (Set.Ioo (-δ) δ).Infinite := Set.Ioo_infinite (by linarith)
      rcases (hinf.diff hfin).nonempty with ⟨t, htIoo, htNotRoot⟩
      have hmemU : w₀ + t • d ∈ U := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        by_cases h0 : ‖d‖ = 0
        · rw [h0, mul_zero]; exact hr
        · have habs : |t| < r / (2 * ‖d‖) := by
            rw [abs_lt]; simpa [δ, h0] using htIoo
          calc |t| * ‖d‖ < (r / (2 * ‖d‖)) * ‖d‖ :=
                mul_lt_mul_of_pos_right habs (norm_pos_iff.mpr (norm_ne_zero_iff.mp h0))
            _ = r / 2 := by field_simp
            _ < r := by linarith
      have hval0 : P.eval t = 0 := by
        rw [hP_eval t, heq _ hmemU]; ring
      have hroot : t ∈ P.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        exact hval0
      exact htNotRoot hroot
    have h1 := hP_eval 1
    rw [hP_zero, Polynomial.eval_zero, one_smul, add_sub_cancel] at h1
    linarith
  -- Step 2: Deduce ℓ = 0!
  have hℓ0 : ℓ = 0 := by
    by_contra hℓne
    have hex_e : ∃ e₁ : EuclideanSpace ℝ (Fin n), ℓ e₁ ≠ 0 := by
      by_contra hall; push Not at hall; exact hℓne (LinearMap.ext hall)
    rcases hex_e with ⟨e₁, he₁⟩
    let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker ℓ
    -- On H, B y y = 0 for all y ∈ H!
    have hBH : ∀ y ∈ H, B y y = 0 := by
      intro y hy
      have h1 := hsq_all y
      have hly : ℓ y = 0 := hy
      rw [hly] at h1
      norm_num at h1
      exact h1
    -- For every y ∈ H and t ≠ 0, B (t e₁ + y) (t e₁ + y) = t * (t B e₁ e₁ + 2 B e₁ y)
    -- and (B(t e₁ + y))^2 = 4 ‖t e₁ + y‖^2 * t^2 (ℓ e₁)^2
    -- Dividing by t^2 and letting t → 0 gives (2 B e₁ y)^2 = 4 ‖y‖^2 (ℓ e₁)^2!
    have hHy : ∀ y ∈ H, (B e₁ y) ^ 2 = ‖y‖ ^ 2 * (ℓ e₁) ^ 2 := by
      intro y hy
      have hly : ℓ y = 0 := hy
      have hfor_t : ∀ t : ℝ, t ≠ 0 →
          (t * B e₁ e₁ + 2 * B e₁ y) ^ 2 = 4 * ‖t • e₁ + y‖ ^ 2 * (ℓ e₁) ^ 2 := by
        intro t ht
        have h1 := hsq_all (t • e₁ + y)
        have hB : B (t • e₁ + y) (t • e₁ + y) = t * (t * B e₁ e₁ + 2 * B e₁ y) := by
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            hB_symm y e₁, hBH y hy]
          ring
        have hL : ℓ (t • e₁ + y) = t * ℓ e₁ := by
          simp only [map_add, map_smul, smul_eq_mul, hly, add_zero]
        rw [hB, hL] at h1
        have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
        apply mul_left_cancel₀ ht2
        linarith
      have hlimL : Tendsto (fun t : ℝ => (t * B e₁ e₁ + 2 * B e₁ y) ^ 2) (𝓝[≠] 0)
          (𝓝 ((0 * B e₁ e₁ + 2 * B e₁ y) ^ 2)) :=
        ((continuous_id.mul continuous_const).add continuous_const).pow 2 |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlimR : Tendsto (fun t : ℝ => 4 * ‖t • e₁ + y‖ ^ 2 * (ℓ e₁) ^ 2) (𝓝[≠] 0)
          (𝓝 (4 * ‖(0 : ℝ) • e₁ + y‖ ^ 2 * (ℓ e₁) ^ 2)) :=
        (((continuous_id.smul continuous_const).add continuous_const).norm.pow 2 |>.const_mul 4 |>.mul_const _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
          (t * B e₁ e₁ + 2 * B e₁ y) ^ 2 = 4 * ‖t • e₁ + y‖ ^ 2 * (ℓ e₁) ^ 2 :=
        eventually_nhdsWithin_of_forall fun t ht => hfor_t t ht
      have heq0 := tendsto_nhds_unique (hlimL.congr' hev) hlimR
      simp only [zero_mul, zero_add, zero_smul] at heq0
      linarith
    -- Since finrank ℝ (EuclideanSpace ℝ (Fin n)) = n ≥ 3, finrank H ≥ n - 1 ≥ 2,
    -- so ker(B e₁) ∩ H is NONZERO!
    have hfinH : 2 ≤ Module.finrank ℝ H := by
      have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
      have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
      have hrange : Module.finrank ℝ (LinearMap.range ℓ) ≤ 1 := by
        have := Submodule.finrank_le (LinearMap.range ℓ)
        simpa using this
      dsimp [H]; omega
    let fH : H →ₗ[ℝ] ℝ := (B e₁).comp H.subtype
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker fH) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker fH
      have hrange : Module.finrank ℝ (LinearMap.range fH) ≤ 1 := by
        have := Submodule.finrank_le (LinearMap.range fH)
        simpa using this
      omega
    have hker_ne_bot : LinearMap.ker fH ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hker_pos; omega
    obtain ⟨⟨y, hyH⟩, hyker, hyne⟩ : ∃ yH : H, yH ∈ LinearMap.ker fH ∧ yH ≠ 0 :=
      Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    have hy_ne0 : y ≠ 0 := fun h0 => hyne (Subtype.ext h0)
    have hBey0 : B e₁ y = 0 := hyker
    have hfinal := hHy y hyH
    rw [hBey0, zero_pow two_ne_zero] at hfinal
    have hpos : 0 < ‖y‖ ^ 2 * (ℓ e₁) ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hy_ne0)) (sq_pos_of_ne_zero he₁)
    linarith
  -- Step 3: Since ℓ = 0, (B w w)^2 = 0 for all w, hence B w w = 0!
  refine ⟨hℓ0, fun w => ?_⟩
  have h1 := hsq_all w
  rw [hℓ0, LinearMap.zero_apply] at h1
  norm_num at h1
  exact h1

/-! ### 6. Lebesgue Measure / Derivative-1 Theorem (`cv:global`, Proposition 9.4 Step 2) -/

/-- **Proposition `cv:global` (9.4), Step 2 (pp. 23–24):**
Let `ℓ > 0`, `Σ ⊆ [0, ℓ]` be closed, and `τ : ℝ → ℝ` be continuous on `Σ` with
`τ '' Σ = [0, ℓ]`. Suppose that for every `s ∈ Σ`, along `Σ \ {s}` the difference
quotient tends to `1`:
  `Tendsto (fun s' => (τ s' - τ s) / (s' - s)) (𝓝[Σ \ {s}] s) (𝓝 1)`.
Then `Σ = [0, ℓ]` and `∀ s ∈ [0, ℓ], τ s = s`! -/
theorem closed_set_deriv_one_eq_id {ℓ : ℝ} (hℓ : 0 < ℓ)
    (S_set : Set ℝ) (hS_sub : S_set ⊆ Set.Icc 0 ℓ) (hS_closed : IsClosed S_set)
    (τ : ℝ → ℝ) (hτ_cont : ContinuousOn τ S_set) (hτ_surj : τ '' S_set = Set.Icc 0 ℓ)
    (hτ_deriv : ∀ s ∈ S_set,
      Tendsto (fun s' => (τ s' - τ s) / (s' - s)) (𝓝[S_set \ {s}] s) (𝓝 1)) :
    S_set = Set.Icc 0 ℓ ∧ ∀ s ∈ Set.Icc 0 ℓ, τ s = s := by
  -- Step A: Show volume (τ '' S_set) ≤ volume S_set using Sm and finite interval covers
  have hmeas_le : volume (τ '' S_set) ≤ volume S_set := by
    -- Enough to show ∀ ε > 0, volume (τ '' S_set) ≤ ENNReal.ofReal (1 + ε) * volume S_set
    suffices hε : ∀ ε : ℝ, 0 < ε → volume (τ '' S_set) ≤ ENNReal.ofReal (1 + ε) * volume S_set by
      by_contra hlt
      push Not at hlt
      have hfin : volume S_set ≠ ⊤ :=
        ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hS_sub)
      have hreal : (volume S_set).toReal < (volume (τ '' S_set)).toReal :=
        ENNReal.toReal_strict_mono (hτ_surj ▸ measure_Icc_lt_top.ne) hlt
      by_cases hzero : volume S_set = 0
      · have h1 := hε 1 zero_lt_one
        rw [hzero, mul_zero] at h1
        have : volume (τ '' S_set) = 0 := nonpos_iff_eq_zero.mp h1
        rw [this, hzero] at hlt; exact lt_irrefl _ hlt
      · have hpos : 0 < (volume S_set).toReal := ENNReal.toReal_pos hzero hfin
        let ε : ℝ := ((volume (τ '' S_set)).toReal - (volume S_set).toReal) / (2 * (volume S_set).toReal)
        have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
        have h1 := hε ε hε_pos
        have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h2
        have hcalc : (1 + ε) * (volume S_set).toReal = ((volume (τ '' S_set)).toReal + (volume S_set).toReal) / 2 := by
          dsimp [ε]; field_simp; ring
        linarith
    intro ε hε
    let Sm : ℕ → Set ℝ := fun m =>
      {s ∈ S_set | ∀ s' ∈ S_set, |s' - s| < 1 / ((m : ℝ) + 1) → |τ s' - τ s| ≤ (1 + ε) * |s' - s|}
    have hSm_mono : Monotone Sm := by
      intro m₁ m₂ hm s hs
      refine ⟨hs.1, fun s' hs' hdist => hs.2 s' hs' ?_⟩
      have h1 : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      exact lt_of_lt_of_le hdist h1
    have hSm_union : (⋃ m, Sm m) = S_set := by
      ext s
      simp only [mem_iUnion]
      constructor
      · rintro ⟨m, hm⟩; exact hm.1
      · intro hs
        have hev := (hτ_deriv s hs).eventually (Metric.ball_mem_nhds (1 : ℝ) hε)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        rcases hev with ⟨δ, hδ, hball⟩
        rcases exists_nat_one_div_lt hδ with ⟨m, hm⟩
        refine ⟨m, hs, fun s' hs' hdist => ?_⟩
        by_cases heq : s' = s
        · simp [heq]
        · have h1 := hball (lt_trans (by simpa [Real.dist_eq] using hdist) hm) ⟨hs', heq⟩
          rw [Real.dist_eq] at h1
          have h2 : |(τ s' - τ s) / (s' - s)| ≤ 1 + ε := by
            have := abs_sub_abs_le_abs_sub ((τ s' - τ s) / (s' - s)) 1
            rw [abs_one] at this; linarith
          rw [abs_div] at h2
          exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr heq))).mp h2
    have hSm_meas : ∀ m : ℕ, volume (τ '' Sm m) ≤ ENNReal.ofReal (1 + ε) * volume (Sm m) := by
      intro m
      let step : ℝ := 1 / (2 * ((m : ℝ) + 1))
      have hstep : 0 < step := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt (ℓ / step)
      let I : Fin N → Set ℝ := fun k => Set.Ico ((k : ℝ) * step) (((k : ℝ) + 1) * step)
      have hI_cover : Sm m ⊆ ⋃ k : Fin N, (Sm m ∩ I k) := by
        intro s hs
        have hs_Icc : s ∈ Set.Icc 0 ℓ := hS_sub hs.1
        let k_nat : ℕ := Nat.floor (s / step)
        have hk_lt : k_nat < N := by
          have h1 : (k_nat : ℝ) ≤ s / step := Nat.floor_le (div_nonneg hs_Icc.1 hstep.le)
          have h2 : s / step ≤ ℓ / step := div_le_div_of_nonneg_right hs_Icc.2 hstep.le
          exact_mod_cast (lt_of_le_of_lt (h1.trans h2) hN)
        refine mem_iUnion.mpr ⟨⟨k_nat, hk_lt⟩, hs, ?_, ?_⟩
        · exact (le_div_iff₀ hstep).mp (Nat.floor_le (div_nonneg hs_Icc.1 hstep.le))
        · exact (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one (s / step))
      have hI_disj : Pairwise (fun k₁ k₂ : Fin N => Disjoint (Sm m ∩ I k₁) (Sm m ∩ I k₂)) := by
        intro k₁ k₂ hne
        wlog hlt : (k₁ : ℕ) < (k₂ : ℕ) generalizing k₁ k₂
        · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne.symm))).symm
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have hk_le : ((k₁ : ℕ) + 1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        have : (((k₁ : ℕ) : ℝ) + 1) * step ≤ (k₂ : ℝ) * step :=
          mul_le_mul_of_nonneg_right hk_le hstep.le
        linarith [hx₁.2.2, hx₂.2.1]
      have hI_meas : ∀ k : Fin N, MeasurableSet (I k) := fun _ => measurableSet_Ico
      let K : NNReal := ⟨1 + ε, by linarith⟩
      have hlip_k : ∀ k : Fin N, LipschitzOnWith K τ (Sm m ∩ I k) := by
        intro k
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro s₁ hs₁ s₂ hs₂
        have hdist : |s₂ - s₁| < 1 / ((m : ℝ) + 1) := by
          have h1 : |s₂ - s₁| ≤ step := by
            rw [abs_le]
            constructor <;> linarith [hs₁.2.1, hs₁.2.2, hs₂.2.1, hs₂.2.2]
          have h2 : step < 1 / ((m : ℝ) + 1) := by
            dsimp [step]
            have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            rw [div_lt_div_iff₀ (by positivity) hmpos]
            linarith
          exact lt_of_le_of_lt h1 h2
        have h := hs₁.1.2 s₂ hs₂.1.1 hdist
        rw [Real.dist_eq, Real.dist_eq, abs_sub_comm s₁ s₂, abs_sub_comm (τ s₁) (τ s₂)]
        exact h
      calc volume (τ '' Sm m)
          ≤ volume (⋃ k : Fin N, τ '' (Sm m ∩ I k)) := by
            rw [← image_iUnion]; exact measure_mono (image_mono hI_cover)
        _ ≤ ∑ k : Fin N, volume (τ '' (Sm m ∩ I k)) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ k : Fin N, ENNReal.ofReal (1 + ε) * volume (Sm m ∩ I k) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← MeasureTheory.hausdorffMeasure_real]
            have h := (hlip_k k).hausdorffMeasure_image_le (d := 1) zero_le_one
            have hK_eq : (K : ℝ≥0∞) ^ (1 : ℝ) = ENNReal.ofReal (1 + ε) := by
              rw [ENNReal.rpow_one]
              exact (ENNReal.ofReal_eq_coe_nnreal (by linarith)).symm
            rw [hK_eq] at h
            exact h
        _ = ENNReal.ofReal (1 + ε) * ∑ k : Fin N, volume (Sm m ∩ I k) := by
            rw [Finset.mul_sum]
        _ = ENNReal.ofReal (1 + ε) * volume (⋃ k : Fin N, (Sm m ∩ I k)) := by
            congr 1
            symm
            have h_eq : ∀ s_fin : Finset (Fin N),
                volume (Sm m ∩ ⋃ k ∈ s_fin, I k) = ∑ k ∈ s_fin, volume (Sm m ∩ I k) := by
              intro s_fin
              refine Finset.induction_on s_fin (by simp) (fun a s_f ha ih_f => ?_)
              rw [Finset.sum_insert ha]
              have hsplit : Sm m ∩ ⋃ k ∈ insert a s_f, I k =
                  (Sm m ∩ I a) ∪ (Sm m ∩ ⋃ k ∈ s_f, I k) := by
                ext x; simp [and_or_left]
              rw [hsplit]
              have hcara := measure_inter_add_diff (μ := volume)
                (Sm m ∩ I a ∪ Sm m ∩ ⋃ k ∈ s_f, I k) (hI_meas a)
              have hinter1 : ((Sm m ∩ I a) ∪ (Sm m ∩ ⋃ k ∈ s_f, I k)) ∩ I a = Sm m ∩ I a := by
                ext x
                simp only [mem_inter_iff, mem_union, mem_iUnion]
                constructor
                · rintro ⟨⟨hx, _⟩ | ⟨hx, _⟩, hIa⟩ <;> exact ⟨hx, hIa⟩
                · rintro ⟨hx, hIa⟩; exact ⟨Or.inl ⟨hx, hIa⟩, hIa⟩
              have hinter2 : ((Sm m ∩ I a) ∪ (Sm m ∩ ⋃ k ∈ s_f, I k)) \ I a =
                  Sm m ∩ ⋃ k ∈ s_f, I k := by
                ext x
                simp only [mem_diff, mem_union, mem_inter_iff, mem_iUnion]
                constructor
                · rintro ⟨⟨_, hIa⟩ | hx, hnot⟩
                  · exact (hnot hIa).elim
                  · exact hx
                · rintro ⟨hx, k, hks, hIk⟩
                  refine ⟨Or.inr ⟨hx, k, hks, hIk⟩, fun hIa => ?_⟩
                  have hne : k ≠ a := fun heq => ha (heq ▸ hks)
                  exact Set.disjoint_left.mp (hI_disj hne) ⟨hx, hIk⟩ ⟨hx, hIa⟩
              rw [hinter1, hinter2] at hcara
              rw [← hcara, ih_f]
            have huniv_eq : (⋃ k : Fin N, Sm m ∩ I k) = Sm m ∩ ⋃ k ∈ (Finset.univ : Finset (Fin N)), I k := by
              ext x; simp
            rw [huniv_eq, h_eq Finset.univ]
        _ ≤ ENNReal.ofReal (1 + ε) * volume (Sm m) := by
            gcongr
            exact iUnion_subset fun k => inter_subset_left
    have hτ_union : τ '' S_set = ⋃ m, τ '' Sm m := by rw [← hSm_union, image_iUnion]
    have hτ_mono : Monotone (fun m => τ '' Sm m) := fun _ _ h => image_mono (hSm_mono h)
    rw [hτ_union, hτ_mono.measure_iUnion]
    refine iSup_le fun m => (hSm_meas m).trans ?_
    gcongr
    rw [← hSm_union]
    exact subset_iUnion Sm m
  -- Step B: Since τ '' S_set = [0, ℓ] and S_set ⊆ [0, ℓ] is closed, S_set = [0, ℓ]!
  have hS_eq : S_set = Set.Icc 0 ℓ := by
    apply subset_antisymm hS_sub
    by_contra hnot
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨x₀, hx₀_Icc, hx₀_not⟩
    rcases Metric.isOpen_iff.mp hS_closed.isOpen_compl x₀ hx₀_not with ⟨δ, hδ, hball⟩
    let a : ℝ := max 0 (x₀ - δ / 2)
    let b : ℝ := min ℓ (x₀ + δ / 2)
    have hab : a < b := by
      dsimp [a, b]
      refine lt_min (max_lt hℓ ?_) (max_lt ?_ ?_) <;> linarith [hx₀_Icc.1, hx₀_Icc.2]
    have hIoo_sub : Set.Ioo a b ⊆ Set.Icc 0 ℓ \ S_set := by
      intro x hx
      refine ⟨⟨le_trans (le_max_left _ _) hx.1.le, le_trans hx.2.le (min_le_left _ _)⟩, ?_⟩
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2, le_max_right (0 : ℝ) (x₀ - δ / 2),
          min_le_right ℓ (x₀ + δ / 2)]
      exact hball hdist
    have hpos_gap : 0 < volume (Set.Icc 0 ℓ \ S_set) :=
      lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
        (measure_mono hIoo_sub)
    have hsum : volume S_set + volume (Set.Icc 0 ℓ \ S_set) = volume (Set.Icc 0 ℓ) := by
      have h1 := measure_union (μ := volume) (s₁ := S_set) (s₂ := Set.Icc 0 ℓ \ S_set)
        disjoint_sdiff_self_right (measurableSet_Icc.diff hS_closed.measurableSet)
      rw [Set.union_diff_cancel hS_sub] at h1
      exact h1.symm
    rw [hτ_surj] at hmeas_le
    have hfin : volume S_set ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hS_sub)
    have hlt_tot : volume S_set < volume (Set.Icc 0 ℓ) := by
      rw [← hsum]
      exact ENNReal.lt_add_right hfin hpos_gap.ne'
    exact not_lt_of_ge hmeas_le hlt_tot
  refine ⟨hS_eq, ?_⟩
  rw [hS_eq] at hτ_cont hτ_surj hτ_deriv
  have hdiff_deriv : ∀ s ∈ Set.Icc 0 ℓ, HasDerivWithinAt (fun x => τ x - x) 0 (Set.Icc 0 ℓ) s := by
    intro s hs
    have h1 : HasDerivWithinAt τ 1 (Set.Icc 0 ℓ) s := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hslope : slope τ s = fun s' => (τ s' - τ s) / (s' - s) := by
        ext s'; simp [slope_def_field]
      rw [hslope]
      exact hτ_deriv s hs
    have h2 : HasDerivWithinAt (fun x : ℝ => x) 1 (Set.Icc 0 ℓ) s := hasDerivWithinAt_id s _
    have hsub : HasDerivWithinAt (fun x => τ x - x) (1 - 1) (Set.Icc 0 ℓ) s := h1.sub h2
    rwa [sub_self] at hsub
  have hdiff_derivAt : ∀ s ∈ Set.Ioo 0 ℓ, HasDerivAt (fun x => τ x - x) 0 s := fun s hs =>
    (hdiff_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hdiff_cont : ContinuousOn (fun x => τ x - x) (Set.Icc 0 ℓ) :=
    hτ_cont.sub continuousOn_id
  have hmono : MonotoneOn (fun x => τ x - x) (Set.Icc 0 ℓ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 ℓ) hdiff_cont
      (fun x hx => (hdiff_derivAt x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdiff_derivAt x (by rwa [interior_Icc] at hx)).deriv])
  have hanti : AntitoneOn (fun x => τ x - x) (Set.Icc 0 ℓ) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 ℓ) hdiff_cont
      (fun x hx => (hdiff_derivAt x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdiff_derivAt x (by rwa [interior_Icc] at hx)).deriv])
  have hconst : ∀ s ∈ Set.Icc 0 ℓ, τ s - s = τ 0 - 0 := fun s hs =>
    le_antisymm (hanti ⟨le_rfl, hℓ.le⟩ hs hs.1) (hmono ⟨le_rfl, hℓ.le⟩ hs hs.1)
  have hτ0 : τ 0 = 0 := by
    have h0_mem : (0 : ℝ) ∈ τ '' Set.Icc 0 ℓ := by rw [hτ_surj]; exact ⟨le_rfl, hℓ.le⟩
    rcases h0_mem with ⟨s₀, hs₀, hτs₀⟩
    have hτ0_le : τ 0 ≤ 0 := by
      have := hconst s₀ hs₀; linarith [hs₀.1]
    have hτ0_ge : 0 ≤ τ 0 := by
      have : τ 0 ∈ Set.Icc 0 ℓ := by rw [← hτ_surj]; exact ⟨0, ⟨le_rfl, hℓ.le⟩, rfl⟩
      exact this.1
    linarith
  intro s hs
  have := hconst s hs
  linarith

/-! ### 7. Unitary Lie-Algebra Constancy & Schur Sphere Descent (`co:const` Lem 17.2, `co:pair` Thm 16.3) -/

/-- For `n ≥ 3`, any two vectors `v₁, v₂ ∈ ℝ^n` have a nonzero vector `ξ ∈ ℝ^n`
orthogonal to both `v₁` and `v₂` (used in `co:const` Lemma 17.2). -/
theorem exists_nonzero_ortho_two {n : ℕ} (hn : 3 ≤ n)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    ∃ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 ∧ ⟪ξ, v₁⟫ = 0 ∧ ⟪ξ, v₂⟫ = 0 := by
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun ξ => WithLp.toLp 2 ![⟪ξ, v₁⟫, ⟪ξ, v₂⟫]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [inner_add_left]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [inner_smul_left] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker f) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have hrange : Module.finrank ℝ (LinearMap.range f) ≤ 2 := by
      have := Submodule.finrank_le (LinearMap.range f)
      simpa [finrank_euclideanSpace_fin] using this
    omega
  have hker_ne_bot : LinearMap.ker f ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨ξ, hξker, hξne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  refine ⟨ξ, hξne, ?_, ?_⟩
  · have h0 : f ξ = 0 := hξker
    have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp 0) h0
    simpa [f] using this
  · have h0 : f ξ = 0 := hξker
    have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp 1) h0
    simpa [f] using this

/-- **Schur Commutant of `u(r)` (`co:pair`, Theorem 16.3):**
If a complex `r × r` matrix `U` commutes with every skew-Hermitian matrix `B` (`Bᴴ = -B`),
then `U = c • 1` is a scalar multiple of the identity matrix! -/
theorem matrix_eq_scalar_of_commute_skewHermitian {r : ℕ} (U : Matrix (Fin r) (Fin r) ℂ)
    (hcomm : ∀ B : Matrix (Fin r) (Fin r) ℂ, Bᴴ = -B → U * B = B * U) :
    ∃ c : ℂ, U = c • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  by_cases hr : r = 0
  · subst hr; exact ⟨0, by ext i; exact Fin.elim0 i⟩
  · let i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    -- 1. U is diagonal: test with B = i • E_{k, k}
    have hdiag : ∀ j k : Fin r, j ≠ k → U j k = 0 := by
      intro j k hjk
      let B : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a b => if a = k ∧ b = k then Complex.I else 0
      have hB : Bᴴ = -B := by
        ext a b
        simp only [B, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply]
        by_cases h : b = k ∧ a = k
        · rw [if_pos h, if_pos ⟨h.2, h.1⟩]; simp
        · have h' : ¬ (a = k ∧ b = k) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
          rw [if_neg h, if_neg h']; simp
      have hjk_eq := congr_fun (congr_fun (hcomm B hB) j) k
      have hlhs : (U * B) j k = U j k * Complex.I := by
        rw [Matrix.mul_apply, Finset.sum_eq_single k]
        · simp [B]
        · intro x _ hxk; simp [B, hxk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      have hrhs : (B * U) j k = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun x _ => by simp [B, hjk]
      rw [hlhs, hrhs] at hjk_eq
      exact (mul_eq_zero.mp hjk_eq).resolve_right Complex.I_ne_zero
    -- 2. All diagonal entries equal U i0 i0: test with real skew-symmetric B = E_{i0, k} - E_{k, i0}
    have hconst : ∀ k : Fin r, U k k = U i0 i0 := by
      intro k
      by_cases hk : k = i0
      · rw [hk]
      · let B : Matrix (Fin r) (Fin r) ℂ :=
          Matrix.of fun a b => (if a = i0 ∧ b = k then (1 : ℂ) else 0) - (if a = k ∧ b = i0 then 1 else 0)
        have hB : Bᴴ = -B := by
          ext a b
          simp only [B, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply, map_sub]
          by_cases h1 : b = i0 ∧ a = k
          · have h2 : ¬ (b = k ∧ a = i0) := fun ⟨hb, _⟩ => hk (hb.symm.trans h1.1)
            have h1' : ¬ (a = i0 ∧ b = k) := fun ⟨ha, _⟩ => hk (h1.2.symm.trans ha)
            rw [if_pos h1, if_neg h2, if_neg h1', if_pos ⟨h1.2, h1.1⟩]; simp
          · by_cases h2 : b = k ∧ a = i0
            · have h2' : ¬ (a = k ∧ b = i0) := fun ⟨ha, _⟩ => hk (ha.symm.trans h2.2)
              rw [if_neg h1, if_pos h2, if_pos ⟨h2.2, h2.1⟩, if_neg h2']; simp
            · have h1' : ¬ (a = i0 ∧ b = k) := fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩
              have h2' : ¬ (a = k ∧ b = i0) := fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩
              rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2']; simp
        have heq := congr_fun (congr_fun (hcomm B hB) i0) k
        have hlhs : (U * B) i0 k = U i0 i0 := by
          rw [Matrix.mul_apply, Finset.sum_eq_single i0]
          · simp [B, hk]
          · intro x _ hxi0; simp [B, hxi0, hk]
          · intro h; exact (h (Finset.mem_univ i0)).elim
        have hrhs : (B * U) i0 k = U k k := by
          rw [Matrix.mul_apply, Finset.sum_eq_single k]
          · simp [B, Ne.symm hk]
          · intro x _ hxk; simp [B, hxk, Ne.symm hk]
          · intro h; exact (h (Finset.mem_univ k)).elim
        rw [hlhs, hrhs] at heq
        exact heq.symm
    refine ⟨U i0 i0, ?_⟩
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
      exact hconst j
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hjk, mul_zero]
      exact hdiag j k hjk

/-- **Connected Sphere Root-of-Unity Descent (`co:pair`, Theorem 16.3):**
If `S` is a connected topological space, `c : S → ℂ` is continuous, `c v ^ r = 1` (`r ≥ 1`)
for all `v ∈ S`, and `c v₀ = 1`, then `c v = 1` for all `v ∈ S`! -/
theorem eq_one_of_pow_eq_one_on_connected {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    {r : ℕ} (hr : 1 ≤ r) (c : S → ℂ) (hc_cont : Continuous c)
    (hpow : ∀ v : S, c v ^ r = 1) (v₀ : S) (hv₀ : c v₀ = 1) :
    ∀ v : S, c v = 1 := by
  -- The set of r-th roots of unity in ℂ is finite, hence discrete; image of connected S is a singleton!
  have hfin : ({z : ℂ | z ^ r = 1}).Finite := by
    let P : Polynomial ℂ := Polynomial.X ^ r - 1
    have hPne : P ≠ 0 := by
      intro h0
      have hcoef := congr_arg (fun q : Polynomial ℂ => q.coeff 0) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        if_neg (by omega), Polynomial.coeff_one_zero, zero_sub] at hcoef
      norm_num at hcoef
    refine (P.roots.toFinset.finite_toSet).subset fun z hz => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
      Polynomial.IsRoot.def, P, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    exact sub_eq_zero.mpr hz
  have hclopen : IsClopen {v : S | c v = 1} := by
    refine ⟨isClosed_singleton.preimage hc_cont, ?_⟩
    have hcompl : ({v : S | c v = 1})ᶜ = c ⁻¹' ({z : ℂ | z ^ r = 1} \ {1}) := by
      ext v
      simp only [mem_compl_iff, mem_setOf_eq, mem_preimage, mem_diff, mem_singleton_iff]
      exact ⟨fun hne => ⟨hpow v, hne⟩, fun h => h.2⟩
    rw [← isClosed_compl_iff, hcompl]
    exact (hfin.subset diff_subset).isClosed.preimage hc_cont
  have hne : ({v : S | c v = 1}).Nonempty := ⟨v₀, hv₀⟩
  have huniv : {v : S | c v = 1} = Set.univ :=
    PreconnectedSpace.isPreconnected_univ.subset_isClopen hclopen
      ⟨v₀, trivial, hv₀⟩ |> fun h => Set.eq_univ_of_univ_subset h
  intro v
  have : v ∈ {v : S | c v = 1} := huniv ▸ trivial
  exact this

/-! ### 8. Concrete Regular-Metric Example Lemmas (`cv:examples`, Proposition 6.3(c),(d),(e)) -/

/-- **Proposition `cv:examples` (6.3(c)), Conjugate Point Comparison:**
If `J : ℝ → ℝ` is twice differentiable on `[a, b]` with `J a = sin (2 η) > 0`,
`J' a = -cos (2 η) < 0` (`0 < η < π/4`), and `J'' t ≤ 0` on `[a, b]` whenever `J t > 0`,
then for `b = a + 2 * sin (2 η) / cos (2 η)`, `J` must vanish at some point in `(a, b]`. -/
theorem conjugate_point_of_concave_jacobi {a η : ℝ} (hη0 : 0 < η) (hη1 : η < Real.pi / 4)
    (J J' : ℝ → ℝ)
    (b : ℝ) (hb : a + Real.sin (2 * η) / Real.cos (2 * η) < b)
    (hJ_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt J (J' t) t)
    (hJ'_anti : ∀ t ∈ Set.Icc a b, (∀ s ∈ Set.Icc a t, 0 < J s) → J' t ≤ J' a)
    (hJa : J a = Real.sin (2 * η))
    (hJ'a : J' a = -Real.cos (2 * η)) :
    ∃ t ∈ Set.Ioc a b, J t = 0 := by
  have hsin_pos : 0 < Real.sin (2 * η) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_pos : 0 < Real.cos (2 * η) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hab : a < b := lt_trans (lt_add_of_pos_right a (div_pos hsin_pos hcos_pos)) hb
  by_contra hno_zero
  push Not at hno_zero
  -- By IVT, since J a > 0 and J has no zero on (a, b], J t > 0 on all of [a, b]
  have hJ_pos : ∀ t ∈ Set.Icc a b, 0 < J t := by
    intro t ht
    by_contra hle
    push Not at hle
    by_cases hta : t = a
    · subst hta; linarith
    · have hcont : ContinuousOn J (Set.Icc a t) := fun x hx =>
        (hJ_deriv x ⟨hx.1, hx.2.trans ht.2⟩).continuousAt.continuousWithinAt
      have hmem : (0 : ℝ) ∈ Set.Icc (J t) (J a) := ⟨hle, by linarith⟩
      rcases intermediate_value_Icc' (lt_of_le_of_ne ht.1 (Ne.symm hta)).le hcont hmem with ⟨c, hc, hJc⟩
      have hca : c ≠ a := fun h => by rw [h, hJa] at hJc; linarith
      exact hno_zero c ⟨lt_of_le_of_ne hc.1 (Ne.symm hca), hc.2.trans ht.2⟩ hJc
  -- By MVT on [a, b], J b - J a = J'(c) * (b - a) ≤ J'(a) * (b - a) < -sin(2 η) = -J a!
  have hmvt := exists_hasDerivAt_eq_slope J J' hab
    (fun x hx => (hJ_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hJ_deriv x ⟨hx.1.le, hx.2.le⟩)
  rcases hmvt with ⟨c, hc, hslope⟩
  have hJ'c : J' c ≤ -Real.cos (2 * η) := hJ'a ▸ hJ'_anti c ⟨hc.1.le, hc.2.le⟩
    (fun s hs => hJ_pos s ⟨hs.1, hs.2.trans hc.2.le⟩)
  have hJb_le : J b ≤ Real.sin (2 * η) - Real.cos (2 * η) * (b - a) := by
    have hmul : J b - J a = J' c * (b - a) := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      rw [hslope]; field_simp
    have : J' c * (b - a) ≤ (-Real.cos (2 * η)) * (b - a) :=
      mul_le_mul_of_nonneg_right hJ'c (sub_pos.mpr hab).le
    linarith
  have hneg : Real.sin (2 * η) - Real.cos (2 * η) * (b - a) < 0 := by
    have h1 : Real.sin (2 * η) / Real.cos (2 * η) < b - a := by linarith
    have h2 := (div_lt_iff₀ hcos_pos).mp h1
    linarith
  linarith [hJ_pos b ⟨hab.le, le_rfl⟩]

/-- **Proposition `cv:examples` (6.3(d),(e)), Non-Conjugacy along Warped-Product Convex Lines:**
If `J : ℝ → ℝ` satisfies `J'' t = q t * J t` with `q t ≥ 0` (here `q = f'' / f ≥ 0` for
convex `f > 0`), and `J t₁ = 0`, `J t₂ = 0` with `t₁ < t₂`, then `J = 0` on `[t₁, t₂]`.
(Proof: `((J J')') = (J')² + q J² ≥ 0`, so `J J'` is monotone and vanishes at `t₁` and `t₂`,
forcing `J' = 0` on `[t₁, t₂]`!) -/
theorem no_two_zeros_of_nonneg_jacobi_ode {t₁ t₂ : ℝ} (ht12 : t₁ < t₂)
    (J J' q : ℝ → ℝ)
    (hq : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ q t)
    (hJ_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt J (J' t) t)
    (hJ'_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt J' (q t * J t) t)
    (h0_1 : J t₁ = 0) (h0_2 : J t₂ = 0) :
    ∀ t ∈ Set.Icc t₁ t₂, J t = 0 := by
  let g : ℝ → ℝ := fun t => J t * J' t
  have hg_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt g ((J' t) ^ 2 + q t * (J t) ^ 2) t := by
    intro t ht
    have h := (hJ_deriv t ht).mul (hJ'_deriv t ht)
    convert h using 1
    ring
  have hg_mono : MonotoneOn g (Set.Icc t₁ t₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hg_deriv t (interior_subset ht)).deriv]
        have := hq t (interior_subset ht)
        positivity)
  have hg0 : ∀ t ∈ Set.Icc t₁ t₂, g t = 0 := by
    intro t ht
    have hle : g t₁ ≤ g t := hg_mono ⟨le_rfl, ht12.le⟩ ht ht.1
    have hge : g t ≤ g t₂ := hg_mono ht ⟨ht12.le, le_rfl⟩ ht.2
    simp only [g, h0_1, h0_2, zero_mul] at hle hge
    linarith
  have hJ'_zero : ∀ t ∈ Set.Ioo t₁ t₂, J' t = 0 := by
    intro t ht
    have h0 : deriv g t = 0 := by
      have hev : g =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun x hx => hg0 x ⟨hx.1.le, hx.2.le⟩
      rw [hev.deriv_eq, deriv_const]
    rw [(hg_deriv t ⟨ht.1.le, ht.2.le⟩).deriv] at h0
    have hq_nn : 0 ≤ q t * (J t) ^ 2 := mul_nonneg (hq t ⟨ht.1.le, ht.2.le⟩) (sq_nonneg _)
    have hsq0 : (J' t) ^ 2 = 0 := by nlinarith [sq_nonneg (J' t)]
    exact sq_eq_zero_iff.mp hsq0
  have hJ_const : ∀ t ∈ Set.Icc t₁ t₂, J t = J t₁ := by
    intro t ht
    have hcont : ContinuousOn J (Set.Icc t₁ t₂) :=
      fun x hx => (hJ_deriv x hx).continuousAt.continuousWithinAt
    have hmono : MonotoneOn J (Set.Icc t₁ t₂) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) hcont
        (fun x hx => (hJ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hJ_deriv x ⟨hx.1.le, hx.2.le⟩).deriv, hJ'_zero x hx])
    have hanti : AntitoneOn J (Set.Icc t₁ t₂) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) hcont
        (fun x hx => (hJ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hJ_deriv x ⟨hx.1.le, hx.2.le⟩).deriv, hJ'_zero x hx])
    exact le_antisymm (hanti ⟨le_rfl, ht12.le⟩ ht ht.1) (hmono ⟨le_rfl, ht12.le⟩ ht ht.1)
  intro t ht
  rw [hJ_const t ht, h0_1]

end GenericRigidity
