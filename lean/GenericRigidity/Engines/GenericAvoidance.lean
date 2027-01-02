-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GenericRigidity.Defs.Core
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Engine 1: Lipschitz-Graph Avoidance and Baire Category for `Q`-Families

Proves the shared generic-family avoidance theorem used at the end of all four parts:
- Part I: Theorems `thm:A` (A), `ci:conf` (3.1), `ci:confcor` (3.2)
- Part II: Theorems `thm:B` (B), `cv:main` (6.1), `cv:regular` (6.2)
- Part III: Theorems `thm:C` (C), `cl:fam` (11.1), `cl:conf` (11.2)
- Part IV: Theorems `thm:D` (D), `co:trace` (15.1), `co:spec` (15.2), `co:local` (15.3)

All results here are 100% unconditional in Mathlib (using only Lean's three standard axioms).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Set Filter MeasureTheory

namespace GenericRigidity

/-! ### 1. Residual sets algebra -/

/-- A countable intersection of residual sets is residual. -/
theorem isResidual_iInter {X : Type*} [TopologicalSpace X] {S : ℕ → Set X}
    (hS : ∀ i, IsResidual (S i)) : IsResidual (⋂ i, S i) := by
  choose U hU_od hU_sub using hS
  let e := Nat.pairEquiv
  refine ⟨fun n => U (e.symm n).1 (e.symm n).2, fun n => hU_od _ _, ?_⟩
  intro x hx
  simp only [mem_iInter] at hx ⊢
  intro i
  apply hU_sub i
  simp only [mem_iInter]
  intro j
  have := hx (e (i, j))
  simpa using this

/-- The intersection of two residual sets is residual. -/
theorem isResidual_inter {X : Type*} [TopologicalSpace X] {S₁ S₂ : Set X}
    (h₁ : IsResidual S₁) (h₂ : IsResidual S₂) : IsResidual (S₁ ∩ S₂) := by
  rcases h₁ with ⟨U₁, hU₁, hsub₁⟩
  rcases h₂ with ⟨U₂, hU₂, hsub₂⟩
  refine ⟨fun n => U₁ n ∩ U₂ n, fun n =>
    ⟨(hU₁ n).1.inter (hU₂ n).1, (hU₁ n).2.inter_of_isOpen_left (hU₂ n).2 (hU₁ n).1⟩, ?_⟩
  intro x hx
  simp only [mem_iInter, mem_inter_iff] at hx ⊢
  exact ⟨hsub₁ (mem_iInter.mpr fun n => (hx n).1), hsub₂ (mem_iInter.mpr fun n => (hx n).2)⟩

/-- Monotonicity of residual sets. -/
theorem IsResidual.mono {X : Type*} [TopologicalSpace X] {S T : Set X}
    (hS : IsResidual S) (hST : S ⊆ T) : IsResidual T := by
  rcases hS with ⟨U, hU, hsub⟩
  exact ⟨U, hU, hsub.trans hST⟩

/-- In a Baire space, every residual set is dense. -/
theorem IsResidual.dense {X : Type*} [TopologicalSpace X] [BaireSpace X] {S : Set X}
    (hS : IsResidual S) : Dense S := by
  rcases hS with ⟨U, hU, hsub⟩
  exact (dense_iInter_of_isOpen (fun n => (hU n).1) (fun n => (hU n).2)).mono hsub

/-- An open dense set is residual. -/
theorem isResidual_of_isOpen_dense {X : Type*} [TopologicalSpace X] {U : Set X}
    (ho : IsOpen U) (hd : Dense U) : IsResidual U :=
  ⟨fun _ => U, fun _ => ⟨ho, hd⟩, fun _ hx => (mem_iInter.mp hx) 0⟩

/-! ### 2. Lipschitz images from lower dimension have Lebesgue measure zero -/

/-- The coordinate inclusion `ℝ^m ↪ ℝ^(m+1)` appending a zero in the last coordinate
is a linear isometry. -/
private def embedHyperplane (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toLinearMap :=
    { toFun := fun x => WithLp.toLp 2 (Fin.snoc x.ofLp 0)
      map_add' := fun x y => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc]
        · simp [Fin.snoc]
      map_smul' := fun c x => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc]
        · simp [Fin.snoc] }
  norm_map' := fun x => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc]

/-- The image of `embedHyperplane m` is a proper submodule of `ℝ^(m+1)`, hence has
Lebesgue measure zero. -/
private theorem volume_range_embedHyperplane (m : ℕ) :
    volume (Set.range (embedHyperplane m)) = 0 := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
    LinearMap.range (embedHyperplane m).toLinearMap
  have hne : H ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (Fin.last m) (1 : ℝ) ∈ H := by
      rw [htop]; trivial
    rcases hmem with ⟨x, hx⟩
    have hlast := congr_arg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => v.ofLp (Fin.last m)) hx
    simp [embedHyperplane, Fin.snoc] at hlast
  exact Measure.addHaar_submodule volume H hne

/-- `μH[d]` is an additive Haar measure on `ℝ^d`. -/
private theorem hausdorff_isAddHaar (d : ℕ) :
    Measure.IsAddHaarMeasure (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) := by
  have h : (d : ℝ) = ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
  rw [h]
  exact MeasureTheory.isAddHaarMeasure_hausdorffMeasure

/-- Any Lipschitz map on a subset `S ⊆ ℝ^m` into `ℝ^(m+1)` has `(m+1)`-dimensional
Hausdorff measure zero. -/
theorem hausdorff_image_eq_zero_of_lipschitzOnWith {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))} {K : NNReal}
    (hf : LipschitzOnWith K f S) :
    (μH[((m + 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (f '' S) = 0 := by
  let ι := embedHyperplane m
  let S' : Set (EuclideanSpace ℝ (Fin (m + 1))) := ι '' S
  let g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z => f (WithLp.toLp 2 (fun i : Fin m => z.ofLp i.castSucc))
  have hgf : ∀ x : EuclideanSpace ℝ (Fin m), g (ι x) = f x := by
    intro x
    have hproj : WithLp.toLp 2 (fun i : Fin m => (ι x).ofLp i.castSucc) = x := by
      ext i
      simp [ι, embedHyperplane, Fin.snoc_castSucc]
    exact congrArg f hproj
  have himg : f '' S = g '' S' := by
    ext y
    simp only [mem_image, S']
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ι x, ⟨x, hx, rfl⟩, hgf x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (hgf x).symm⟩
  have hlip : LipschitzOnWith K g S' := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    rw [hgf x₁, hgf x₂, ι.isometry.edist_eq]
    exact hf hx₁ hx₂
  have : Measure.IsAddHaarMeasure
      (μH[((m + 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin (m + 1)))) :=
    hausdorff_isAddHaar (m + 1)
  have hH_ne : LinearMap.range (embedHyperplane m).toLinearMap ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (Fin.last m) (1 : ℝ) ∈
        LinearMap.range (embedHyperplane m).toLinearMap := by
      rw [htop]; trivial
    rcases hmem with ⟨x, hx⟩
    have hlast := congr_arg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => v.ofLp (Fin.last m)) hx
    simp [embedHyperplane, Fin.snoc] at hlast
  have hS'_H : (μH[((m + 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin (m + 1)))) S' = 0 :=
    measure_mono_null (image_subset_range ι S)
      (Measure.addHaar_submodule (μH[((m + 1 : ℕ) : ℝ)]) _ hH_ne)
  rw [himg]
  have hle := hlip.hausdorffMeasure_image_le (d := ((m + 1 : ℕ) : ℝ)) (by positivity)
  rw [hS'_H, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Equivalence `ℝ^k × ℝ^r ≃ ℝ^(k + r)` with Lipschitz bound `√2` in both directions
(in fact, an isometry for the `ℓ²` product, and Lipschitz for the `max` product metric). -/
private def prodToSum (k r : ℕ) :
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin (k + r)) :=
  fun p => WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)

private def sumToProd (k r : ℕ) :
    EuclideanSpace ℝ (Fin (k + r)) → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin r) :=
  fun z => (WithLp.toLp 2 (fun i : Fin k => z.ofLp (Fin.castAdd r i)),
            WithLp.toLp 2 (fun j : Fin r => z.ofLp (Fin.natAdd k j)))

private theorem sumToProd_lipschitz (k r : ℕ) :
    LipschitzWith 1 (sumToProd k r) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z₁ z₂
  rw [NNReal.coe_one, one_mul, Prod.dist_eq]
  apply max_le
  · rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    rw [Fin.sum_univ_add]
    have hnn : 0 ≤ ∑ j : Fin r, ‖(z₁ - z₂).ofLp (Fin.natAdd k j)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hfst : ∑ i : Fin k, ‖((sumToProd k r z₁).1 - (sumToProd k r z₂).1).ofLp i‖ ^ 2 =
        ∑ i : Fin k, ‖(z₁ - z₂).ofLp (Fin.castAdd r i)‖ ^ 2 := by
      rfl
    linarith
  · rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    rw [Fin.sum_univ_add]
    have hnn : 0 ≤ ∑ i : Fin k, ‖(z₁ - z₂).ofLp (Fin.castAdd r i)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsnd : ∑ j : Fin r, ‖((sumToProd k r z₁).2 - (sumToProd k r z₂).2).ofLp j‖ ^ 2 =
        ∑ j : Fin r, ‖(z₁ - z₂).ofLp (Fin.natAdd k j)‖ ^ 2 := by
      rfl
    linarith

private theorem sumToProd_prodToSum (k r : ℕ)
    (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin r)) :
    sumToProd k r (prodToSum k r p) = p := by
  ext i
  · simp [sumToProd, prodToSum, Fin.append]
  · simp [sumToProd, prodToSum, Fin.append]

/-- Key measure-zero lemma (Paper Section 5 / 10 / 14 / 18):
If `Q` is a compact `k`-dimensional parameter space and `D ⊆ ℝ^(k + 1 + r)` admits a map
`ψ : D → Q × ℝ^r` whose inverse on `ψ(D)` is Lipschitz (equivalently,
`‖y₁ - y₂‖ ≤ C' * (dist (q y₁) (q y₂) + ‖t y₁ - t y₂‖)` for all `y₁, y₂ ∈ D`),
then `D` has `((k + 1) + r)`-dimensional Hausdorff measure zero in `ℝ^(k + 1 + r)`. -/
theorem hausdorff_eq_zero_of_param_lip_bound {Q : Type*} [PseudoMetricSpace Q] {k r : ℕ}
    (hQ : CompactParamManifold Q k)
    (D : Set (EuclideanSpace ℝ (Fin ((k + 1) + r))))
    (q : EuclideanSpace ℝ (Fin ((k + 1) + r)) → Q)
    (t : EuclideanSpace ℝ (Fin ((k + 1) + r)) → EuclideanSpace ℝ (Fin r))
    (C' : ℝ) (hC' : 0 ≤ C')
    (hbound : ∀ y₁ ∈ D, ∀ y₂ ∈ D, ‖y₁ - y₂‖ ≤ C' * (dist (q y₁) (q y₂) + ‖t y₁ - t y₂‖)) :
    (μH[(((k + 1) + r : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin ((k + 1) + r)))) D = 0 := by
  -- Reindex Fin ((k + 1) + r) ≃ Fin ((k + r) + 1) via a linear isometry equivalence
  let eFin : Fin ((k + 1) + r) ≃ Fin ((k + r) + 1) := finCongr (by omega)
  let eIso : EuclideanSpace ℝ (Fin ((k + 1) + r)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((k + r) + 1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eFin
  -- Cover D by finitely many chart preimages D_i
  have hcover : D ⊆ ⋃ i : Fin hQ.numCharts, {y ∈ D | ∃ x ∈ hQ.chartDom i, hQ.chartMap i x = q y} := by
    intro y hy
    rcases hQ.chartCover (q y) with ⟨i, x, hx, hxq⟩
    exact mem_iUnion.mpr ⟨i, hy, x, hx, hxq⟩
  refine measure_mono_null hcover ?_
  rw [measure_iUnion_null_iff]
  intro i
  -- For each chart i, pull back to a subset of ℝ^(k + r) and show the map to ℝ^((k + r) + 1) is Lipschitz
  let Di : Set (EuclideanSpace ℝ (Fin ((k + 1) + r))) :=
    {y ∈ D | ∃ x ∈ hQ.chartDom i, hQ.chartMap i x = q y}
  rcases hQ.chartLip i with ⟨K_i, hK_i⟩
  -- For each y ∈ Di, choose x_y ∈ chartDom i with chartMap i x_y = q y
  let S : Set (EuclideanSpace ℝ (Fin (k + r))) :=
    {z | ∃ y ∈ Di, (sumToProd k r z).1 ∈ hQ.chartDom i ∧
      hQ.chartMap i (sumToProd k r z).1 = q y ∧ (sumToProd k r z).2 = t y}
  -- Define inverse map F : ℝ^(k + r) → ℝ^((k + r) + 1) on S
  have huniq : ∀ z ∈ S, ∀ y₁ ∈ Di, ∀ y₂ ∈ Di,
      hQ.chartMap i (sumToProd k r z).1 = q y₁ → (sumToProd k r z).2 = t y₁ →
      hQ.chartMap i (sumToProd k r z).1 = q y₂ → (sumToProd k r z).2 = t y₂ →
      y₁ = y₂ := by
    intro z _ y₁ hy₁ y₂ hy₂ hq₁ ht₁ hq₂ ht₂
    have hqeq : q y₁ = q y₂ := hq₁.symm.trans hq₂
    have hteq : t y₁ = t y₂ := ht₁.symm.trans ht₂
    have hle := hbound y₁ hy₁.1 y₂ hy₂.1
    rw [hqeq, hteq, dist_self, sub_self, norm_zero, add_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  classical
  let F : EuclideanSpace ℝ (Fin (k + r)) → EuclideanSpace ℝ (Fin ((k + r) + 1)) :=
    fun z => if hz : z ∈ S then eIso hz.choose else 0
  have hF_prop : ∀ (z : EuclideanSpace ℝ (Fin (k + r))) (hz : z ∈ S),
      hz.choose ∈ Di ∧ hQ.chartMap i (sumToProd k r z).1 = q hz.choose ∧
        (sumToProd k r z).2 = t hz.choose := fun z hz =>
    ⟨hz.choose_spec.1, hz.choose_spec.2.2.1, hz.choose_spec.2.2.2⟩
  -- Check that eIso '' Di ⊆ F '' S
  have hsub : eIso '' Di ⊆ F '' S := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hy.2 with ⟨x, hx, hxq⟩
    let z := prodToSum k r (x, t y)
    have hz : z ∈ S := ⟨y, hy, by simpa [z, sumToProd_prodToSum] using hx,
      by simpa [z, sumToProd_prodToSum] using hxq, by simp [z, sumToProd_prodToSum]⟩
    refine ⟨z, hz, ?_⟩
    simp only [F, dif_pos hz]
    congr 1
    exact huniq z hz hz.choose (hF_prop z hz).1 y hy
      (hF_prop z hz).2.1 (hF_prop z hz).2.2
      (by simpa [z, sumToProd_prodToSum] using hxq)
      (by simp [z, sumToProd_prodToSum])
  -- Show F is Lipschitz on S with constant K_tot = C' * (K_i + 1)
  let K_tot : NNReal := ⟨C' * ((K_i : ℝ) + 1), mul_nonneg hC' (by positivity)⟩
  have hFlip : LipschitzOnWith K_tot F S := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z₁ hz₁ z₂ hz₂
    simp only [F, dif_pos hz₁, dif_pos hz₂]
    rw [eIso.isometry.dist_eq, dist_eq_norm]
    have hp₁ := hF_prop z₁ hz₁
    have hp₂ := hF_prop z₂ hz₂
    have hb := hbound _ hp₁.1.1 _ hp₂.1.1
    rw [← hp₁.2.1, ← hp₂.2.1, ← hp₁.2.2, ← hp₂.2.2] at hb
    have h1 : dist (hQ.chartMap i (sumToProd k r z₁).1) (hQ.chartMap i (sumToProd k r z₂).1) ≤
        (K_i : ℝ) * dist (sumToProd k r z₁).1 (sumToProd k r z₂).1 :=
      hK_i.dist_le_mul _ hz₁.choose_spec.2.1 _ hz₂.choose_spec.2.1
    have hsum := (sumToProd_lipschitz k r).dist_le_mul z₁ z₂
    rw [NNReal.coe_one, one_mul, Prod.dist_eq] at hsum
    have hd1 : dist (sumToProd k r z₁).1 (sumToProd k r z₂).1 ≤ dist z₁ z₂ :=
      (le_max_left _ _).trans hsum
    have hd2 : ‖(sumToProd k r z₁).2 - (sumToProd k r z₂).2‖ ≤ dist z₁ z₂ := by
      rw [← dist_eq_norm]; exact (le_max_right _ _).trans hsum
    calc ‖hz₁.choose - hz₂.choose‖
        ≤ C' * (dist (hQ.chartMap i (sumToProd k r z₁).1) (hQ.chartMap i (sumToProd k r z₂).1) +
            ‖(sumToProd k r z₁).2 - (sumToProd k r z₂).2‖) := hb
      _ ≤ C' * ((K_i : ℝ) * dist z₁ z₂ + dist z₁ z₂) := by
          apply mul_le_mul_of_nonneg_left _ hC'
          linarith [mul_le_mul_of_nonneg_left hd1 K_i.coe_nonneg]
      _ = (K_tot : ℝ) * dist z₁ z₂ := by
          show C' * ((K_i : ℝ) * dist z₁ z₂ + dist z₁ z₂) = (C' * ((K_i : ℝ) + 1)) * dist z₁ z₂
          ring
  have hvol_img : (μH[(((k + r) + 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin ((k + r) + 1))))
      (eIso '' Di) = 0 :=
    measure_mono_null hsub (hausdorff_image_eq_zero_of_lipschitzOnWith hFlip)
  have hdim_eq : ((((k + 1) + r : ℕ) : ℝ)) = ((((k + r) + 1 : ℕ) : ℝ)) := by
    have hnat : (k + 1) + r = (k + r) + 1 := by omega
    exact congrArg (Nat.cast : ℕ → ℝ) hnat
  rw [hdim_eq]
  have hd_nn : (0 : ℝ) ≤ (((k + r) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hiso := eIso.isometry.hausdorffMeasure_image (d := (((k + r) + 1 : ℕ) : ℝ)) (Or.inl hd_nn) Di
  rw [← hiso, hvol_img]

/-! ### 3. Main Generic Avoidance Theorem for `Q`-Families (Parts I–IV) -/

/-- For a single closed `(k + 1, r)`-Lipschitz graph `A ⊆ C` and compact subset
`Q_j = {q | χ₀ q ≥ 1 / (j + 1)}`, the set of families `G ∈ Fam` with `G(Q_j) ∩ A = ∅`
is **open and dense** in `Fam`. -/
theorem isOpen_and_dense_avoid_lipGraph {Q C D Fam : Type*}
    [PseudoMetricSpace Q] [TopologicalSpace C] [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace Fam] {k : ℕ}
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q C D Fam)
    {A : Set C} (hA : LipGraphData F.diff (k + 1) A) (j : ℕ) :
    let Qj : Set Q := {q : Q | (1 : ℝ) / ((j : ℝ) + 1) ≤ F.χ₀ q}
    IsOpen {G : Fam | ∀ q ∈ Qj, F.eval G q ∉ A} ∧
    Dense {G : Fam | ∀ q ∈ Qj, F.eval G q ∉ A} := by
  have : CompactSpace Q := hQ.compact
  intro Qj
  have hQj_closed : IsClosed Qj :=
    isClosed_le continuous_const F.χ₀_continuous
  -- 1. Openness: complement is the projection of the closed set {(G, q) ∈ Fam × Qj | G(q) ∈ A}
  have hopen : IsOpen {G : Fam | ∀ q ∈ Qj, F.eval G q ∉ A} := by
    rw [← isClosed_compl_iff]
    have heq : ({G : Fam | ∀ q ∈ Qj, F.eval G q ∉ A})ᶜ =
        Prod.fst '' ({p : Fam × Q | F.eval p.1 p.2 ∈ A} ∩ (univ ×ˢ Qj)) := by
      ext G
      simp only [mem_compl_iff, mem_setOf_eq, not_forall, Classical.not_not,
        mem_image, mem_inter_iff, mem_prod, mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨q, hq, hGA⟩
        exact ⟨G, q, ⟨hGA, hq⟩, rfl⟩
      · rintro ⟨G', q, ⟨hGA, hq⟩, rfl⟩
        exact ⟨q, hq, hGA⟩
    rw [heq]
    have hcl : IsClosed ({p : Fam × Q | F.eval p.1 p.2 ∈ A} ∩ (univ ×ˢ Qj)) :=
      (hA.isClosed.preimage F.eval_continuous).inter (isClosed_univ.prod hQj_closed)
    exact isClosedMap_fst_of_compactSpace _ hcl
  -- 2. Density: perturb G by G_y(q) = G(q) + χ₀(q) • y; the bad set D_bad has measure zero
  have hdense : Dense {G : Fam | ∀ q ∈ Qj, F.eval G q ∉ A} := by
    rw [dense_iff_inter_open]
    intro U hU ⟨G, hGU⟩
    rcases F.perturb hA.split G with
      ⟨ρ, hρ, G_pert, hcont, h0, hprY, hprZ, L_G, hLG_nn, hLG⟩
    rcases F.χ₀_lip with ⟨L_χ, hLχ⟩
    have hmem : G_pert ⁻¹' U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin ((k + 1) + hA.r))) := by
      have : U ∈ 𝓝 (G_pert 0) := by rw [h0]; exact hU.mem_nhds hGU
      exact hcont.preimage_mem_nhds this
    rcases Metric.mem_nhds_iff.mp hmem with ⟨δ₀, hδ₀, hball₀⟩
    let δ : ℝ := min δ₀ ρ
    have hδ : 0 < δ := lt_min hδ₀ hρ
    let B : Set (EuclideanSpace ℝ (Fin ((k + 1) + hA.r))) := Metric.ball 0 δ
    let D_bad : Set (EuclideanSpace ℝ (Fin ((k + 1) + hA.r))) :=
      {y ∈ B | ∃ q ∈ Qj, F.eval (G_pert y) q ∈ A}
    -- Choose q(y) ∈ Qj and t(y) = θ(G_y(q(y))) for y ∈ D_bad
    classical
    by_cases hQne : Nonempty Q
    · have : Nonempty Q := hQne
      let q_sel : EuclideanSpace ℝ (Fin ((k + 1) + hA.r)) → Q :=
        fun y => if hy : ∃ q ∈ Qj, F.eval (G_pert y) q ∈ A then hy.choose else Classical.arbitrary Q
      let t_sel : EuclideanSpace ℝ (Fin ((k + 1) + hA.r)) → EuclideanSpace ℝ (Fin hA.r) :=
        fun y => hA.θ (F.eval (G_pert y) (q_sel y))
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      let C_raw : ℝ := hA.C_lip * L_G + L_G + ρ * (L_χ : ℝ)
      let C' : ℝ := ((j : ℝ) + 1) * max C_raw hA.C_lip
      have hC'_nn : 0 ≤ C' := by
        apply mul_nonneg hj_pos.le
        exact le_max_of_le_right hA.C_lip_nonneg
      have hbound : ∀ y₁ ∈ D_bad, ∀ y₂ ∈ D_bad,
          ‖y₁ - y₂‖ ≤ C' * (dist (q_sel y₁) (q_sel y₂) + ‖t_sel y₁ - t_sel y₂‖) := by
        intro y₁ hy₁ y₂ hy₂
        have hy₁_le : ‖y₁‖ ≤ ρ := by
          have : ‖y₁‖ < δ := by simpa [B, Metric.mem_ball, dist_zero_right] using hy₁.1
          exact (this.trans_le (min_le_right _ _)).le
        have hy₂_le : ‖y₂‖ ≤ ρ := by
          have : ‖y₂‖ < δ := by simpa [B, Metric.mem_ball, dist_zero_right] using hy₂.1
          exact (this.trans_le (min_le_right _ _)).le
        have hq₁_mem : q_sel y₁ ∈ Qj ∧ F.eval (G_pert y₁) (q_sel y₁) ∈ A := by
          simp only [q_sel, dif_pos hy₁.2]; exact hy₁.2.choose_spec
        have hq₂_mem : q_sel y₂ ∈ Qj ∧ F.eval (G_pert y₂) (q_sel y₂) ∈ A := by
          simp only [q_sel, dif_pos hy₂.2]; exact hy₂.2.choose_spec
        have hχ₁ : (1 : ℝ) / ((j : ℝ) + 1) ≤ F.χ₀ (q_sel y₁) := hq₁_mem.1
        have hχ₁_nn : 0 ≤ F.χ₀ (q_sel y₁) := F.χ₀_nonneg _
        have hYeq := hprY y₁ y₂ hy₁_le hy₂_le (q_sel y₁) (q_sel y₂)
        have hZeq := hprZ y₁ y₂ hy₁_le hy₂_le (q_sel y₁) (q_sel y₂)
        have hlip := hA.lip_ineq _ hq₁_mem.2 _ hq₂_mem.2
        rw [hZeq] at hlip
        have hident : F.χ₀ (q_sel y₁) • (y₁ - y₂) =
            hA.split.prY (F.diff (F.eval (G_pert y₁) (q_sel y₁)) (F.eval (G_pert y₂) (q_sel y₂))) -
            hA.split.prY (F.diff (F.eval G (q_sel y₁)) (F.eval G (q_sel y₂))) -
            (F.χ₀ (q_sel y₁) - F.χ₀ (q_sel y₂)) • y₂ := by
          rw [hYeq, smul_sub, sub_smul]
          abel
        have hnorm_lhs : ‖F.χ₀ (q_sel y₁) • (y₁ - y₂)‖ = F.χ₀ (q_sel y₁) * ‖y₁ - y₂‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ₁_nn]
        have htri : F.χ₀ (q_sel y₁) * ‖y₁ - y₂‖ ≤
            ‖hA.split.prY (F.diff (F.eval (G_pert y₁) (q_sel y₁)) (F.eval (G_pert y₂) (q_sel y₂)))‖ +
            ‖hA.split.prY (F.diff (F.eval G (q_sel y₁)) (F.eval G (q_sel y₂)))‖ +
            |F.χ₀ (q_sel y₁) - F.χ₀ (q_sel y₂)| * ‖y₂‖ := by
          rw [← hnorm_lhs, hident]
          calc ‖_ - _ - _‖
              ≤ ‖_ - _‖ + ‖(F.χ₀ (q_sel y₁) - F.χ₀ (q_sel y₂)) • y₂‖ := norm_sub_le _ _
            _ ≤ (‖_‖ + ‖_‖) + |F.χ₀ (q_sel y₁) - F.χ₀ (q_sel y₂)| * ‖y₂‖ := by
                gcongr
                · exact norm_sub_le _ _
                · rw [norm_smul, Real.norm_eq_abs]
        have hχ_diff : |F.χ₀ (q_sel y₁) - F.χ₀ (q_sel y₂)| ≤ (L_χ : ℝ) * dist (q_sel y₁) (q_sel y₂) := by
          simpa [Real.dist_eq] using hLχ.dist_le_mul (q_sel y₁) (q_sel y₂)
        have hG_b := hLG (q_sel y₁) (q_sel y₂)
        have hstep : (1 : ℝ) / ((j : ℝ) + 1) * ‖y₁ - y₂‖ ≤
            C_raw * dist (q_sel y₁) (q_sel y₂) + hA.C_lip * ‖t_sel y₁ - t_sel y₂‖ := by
          have h1 : (1 : ℝ) / ((j : ℝ) + 1) * ‖y₁ - y₂‖ ≤ F.χ₀ (q_sel y₁) * ‖y₁ - y₂‖ :=
            mul_le_mul_of_nonneg_right hχ₁ (norm_nonneg _)
          have h2 : |F.χ₀ (q_sel y₁) - F.χ₀ (q_sel y₂)| * ‖y₂‖ ≤
              (L_χ : ℝ) * dist (q_sel y₁) (q_sel y₂) * ρ := by
            calc |F.χ₀ (q_sel y₁) - F.χ₀ (q_sel y₂)| * ‖y₂‖
                ≤ ((L_χ : ℝ) * dist (q_sel y₁) (q_sel y₂)) * ‖y₂‖ :=
                  mul_le_mul_of_nonneg_right hχ_diff (norm_nonneg _)
              _ ≤ ((L_χ : ℝ) * dist (q_sel y₁) (q_sel y₂)) * ρ :=
                  mul_le_mul_of_nonneg_left hy₂_le (mul_nonneg L_χ.coe_nonneg dist_nonneg)
          have h3 : hA.C_lip * (hA.split.snorm (hA.split.prZ (F.diff (F.eval G (q_sel y₁)) (F.eval G (q_sel y₂)))) +
              ‖t_sel y₁ - t_sel y₂‖) ≤
              hA.C_lip * (L_G * dist (q_sel y₁) (q_sel y₂) + ‖t_sel y₁ - t_sel y₂‖) := by
            apply mul_le_mul_of_nonneg_left _ hA.C_lip_nonneg
            linarith [hG_b.2]
          dsimp only [C_raw, t_sel] at h3 ⊢
          linarith
        have hstep2 : (1 : ℝ) / ((j : ℝ) + 1) * ‖y₁ - y₂‖ ≤
            max C_raw hA.C_lip * (dist (q_sel y₁) (q_sel y₂) + ‖t_sel y₁ - t_sel y₂‖) := by
          have hm1 : C_raw ≤ max C_raw hA.C_lip := le_max_left _ _
          have hm2 : hA.C_lip ≤ max C_raw hA.C_lip := le_max_right _ _
          calc (1 : ℝ) / ((j : ℝ) + 1) * ‖y₁ - y₂‖
              ≤ C_raw * dist (q_sel y₁) (q_sel y₂) + hA.C_lip * ‖t_sel y₁ - t_sel y₂‖ := hstep
            _ ≤ max C_raw hA.C_lip * dist (q_sel y₁) (q_sel y₂) +
                max C_raw hA.C_lip * ‖t_sel y₁ - t_sel y₂‖ := by
                  gcongr
            _ = max C_raw hA.C_lip * (dist (q_sel y₁) (q_sel y₂) + ‖t_sel y₁ - t_sel y₂‖) := by ring
        have := mul_le_mul_of_nonneg_left hstep2 hj_pos.le
        have hlhs : ((j : ℝ) + 1) * ((1 : ℝ) / ((j : ℝ) + 1) * ‖y₁ - y₂‖) = ‖y₁ - y₂‖ := by
          field_simp
        rw [hlhs] at this
        simpa [C', mul_assoc] using this
      have hD_zero : (μH[(((k + 1) + hA.r : ℕ) : ℝ)] :
          Measure (EuclideanSpace ℝ (Fin ((k + 1) + hA.r)))) D_bad = 0 :=
        hausdorff_eq_zero_of_param_lip_bound hQ D_bad q_sel t_sel C' hC'_nn hbound
      have : Measure.IsAddHaarMeasure
          (μH[(((k + 1) + hA.r : ℕ) : ℝ)] :
            Measure (EuclideanSpace ℝ (Fin ((k + 1) + hA.r)))) :=
        hausdorff_isAddHaar ((k + 1) + hA.r)
      have hB_pos : 0 < (μH[(((k + 1) + hA.r : ℕ) : ℝ)] :
          Measure (EuclideanSpace ℝ (Fin ((k + 1) + hA.r)))) B :=
        Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr hδ)
      have hne : (B \ D_bad).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
        have := measure_mono_null hemp hD_zero
        exact hB_pos.ne' this
      rcases hne with ⟨y, hyB, hyNotBad⟩
      have hyU : G_pert y ∈ U := by
        apply hball₀
        have : dist y 0 < δ := hyB
        exact this.trans_le (min_le_left _ _)
      refine ⟨G_pert y, hyU, ?_⟩
      intro q hq hA_mem
      exact hyNotBad ⟨hyB, q, hq, hA_mem⟩
    · -- Q is empty: G itself avoids A vacuously
      exact ⟨G, hGU, fun q _ => (hQne ⟨q⟩).elim⟩
  exact ⟨hopen, hdense⟩

/-- **Unified Generic Family Avoidance Theorem (Parts I–IV):**
If `E ⊆ C` is covered by countably many closed `(k + 1, r)`-Lipschitz graphs, then
the set of `Q`-families `G ∈ Fam` such that `G(q) ∉ E` for every `q ∈ Q \ Q₀` is
**residual** in `Fam`. -/
theorem isResidual_avoid_coveredByLipGraphs {Q C D Fam : Type*}
    [PseudoMetricSpace Q] [TopologicalSpace C] [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace Fam] {k : ℕ}
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q C D Fam)
    {E : Set C} (hcov : CoveredByLipGraphs F.diff (k + 1) E) :
    IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → F.eval G q ∉ E} := by
  rcases hcov with ⟨A, hA, hEsub⟩
  have hres_n : ∀ n : ℕ, IsResidual {G : Fam | ∀ q : Q, q ∉ F.Q₀ → F.eval G q ∉ A n} := by
    intro n
    rcases hA n with ⟨hAn⟩
    have hres_j : ∀ j : ℕ, IsResidual
        {G : Fam | ∀ q : Q, (1 : ℝ) / ((j : ℝ) + 1) ≤ F.χ₀ q → F.eval G q ∉ A n} := by
      intro j
      have h := isOpen_and_dense_avoid_lipGraph hQ F hAn j
      exact isResidual_of_isOpen_dense h.1 h.2
    refine (isResidual_iInter hres_j).mono ?_
    intro G hG q hqNotQ₀
    have hpos : 0 < F.χ₀ q :=
      lt_of_le_of_ne (F.χ₀_nonneg q) (Ne.symm (mt (F.χ₀_zero_iff q).mp hqNotQ₀))
    rcases exists_nat_one_div_lt hpos with ⟨j, hj⟩
    exact (mem_iInter.mp hG j) q hj.le
  refine (isResidual_iInter hres_n).mono ?_
  intro G hG q hqNotQ₀ hGE
  rcases mem_iUnion.mp (hEsub hGE) with ⟨n, hn⟩
  exact (mem_iInter.mp hG n) q hqNotQ₀ hn

/-- Specialization to `Q₀ = ∅`: for a generic `Q`-family, `G(q) ∉ E` for ALL `q ∈ Q`. -/
theorem isResidual_avoid_coveredByLipGraphs_all {Q C D Fam : Type*}
    [PseudoMetricSpace Q] [TopologicalSpace C] [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace Fam] {k : ℕ}
    (hQ : CompactParamManifold Q k)
    (F : FamilySpace Q C D Fam) (hQ₀ : F.Q₀ = ∅)
    {E : Set C} (hcov : CoveredByLipGraphs F.diff (k + 1) E) :
    IsResidual {G : Fam | ∀ q : Q, F.eval G q ∉ E} := by
  refine (isResidual_avoid_coveredByLipGraphs hQ F hcov).mono ?_
  intro G hG q
  exact hG q (by simp [hQ₀])

end GenericRigidity

