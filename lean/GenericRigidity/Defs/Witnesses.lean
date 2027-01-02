-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GenericRigidity.Defs.Core
public import GenericRigidity.Engines.GenericAvoidance
public import GenericRigidity.Engines.CountableCover
public import GenericRigidity.Engines.ConeBootstrap
public import GenericRigidity.Engines.OperatorStability
public import GenericRigidity.Engines.FocalAndAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Concrete Non-Vacuous Witnesses for Core Structures

Every core structure in `GenericRigidity.Defs.Core` is instantiated on explicit,
non-degenerate Euclidean spaces and parameter manifolds (`Q = Unit` with `k = 0`,
`Q = [0, 1]` with `k = 1`, `D = ℝ^m`, nontrivial Lipschitz graphs, nontrivial
families avoided by generic perturbations), demonstrating joint consistency and
non-vacuity of all hypotheses.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Set

namespace GenericRigidity.Witnesses

/-- Concrete witness for `CompactParamManifold Unit 0` (the point parameter space
yielding the single-metric / single-connection corollaries of Theorems A, B, C, D). -/
def pointParamManifold : CompactParamManifold Unit 0 where
  compact := inferInstance
  numCharts := 1
  chartDom := fun _ => Set.univ
  chartMap := fun _ _ => ()
  chartLip := fun _ => ⟨0, fun _ _ _ _ => by simp⟩
  chartCover := fun _ => ⟨0, 0, trivial, rfl⟩

/-- Concrete witness for `CompactParamManifold (Set.Icc (0 : ℝ) 1) 1` (the closed unit
interval `[0, 1]`, used for generic paths between two metrics or connections). -/
def intervalParamManifold : CompactParamManifold (Set.Icc (0 : ℝ) 1) 1 where
  compact := isCompact_iff_compactSpace.mp isCompact_Icc
  numCharts := 1
  chartDom := fun _ => {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
  chartMap := fun _ x => ⟨max 0 (min 1 (x.ofLp 0)), by
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_left _ _)⟩
  chartLip := fun _ => ⟨1, by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq]
    dsimp only
    have hx' : max 0 (min 1 (x.ofLp 0)) = x.ofLp 0 := by
      rw [min_eq_right hx.2, max_eq_right hx.1]
    have hy' : max 0 (min 1 (y.ofLp 0)) = y.ofLp 0 := by
      rw [min_eq_right hy.2, max_eq_right hy.1]
    rw [hx', hy', dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    have hsub : (x - y).ofLp 0 = x.ofLp 0 - y.ofLp 0 := rfl
    rw [hsub, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]⟩
  chartCover := fun q => ⟨0, WithLp.toLp 2 (fun _ : Fin 1 => (q : ℝ)), q.2, by
    ext
    simp [min_eq_right q.2.2, max_eq_right q.2.1]⟩

/-- Concrete witness for `FinDimSplitting (EuclideanSpace ℝ (Fin m)) m` (the trivial
splitting `ℝ^m = ℝ^m ⊕ 0` with standard Euclidean norm). -/
def trivialEuclideanSplit (m : ℕ) : FinDimSplitting (EuclideanSpace ℝ (Fin m)) m where
  embY := LinearMap.id
  prY := LinearMap.id
  prZ := 0
  prY_embY := fun _ => rfl
  prZ_embY := fun _ => rfl
  prY_prZ := fun _ => map_zero _
  decomp := fun d => add_zero d
  snorm := fun d => ‖d‖
  snorm_nonneg := norm_nonneg
  snorm_zero := norm_zero
  snorm_neg := norm_neg
  snorm_add_le := norm_add_le
  snorm_smul := fun a d => by rw [norm_smul, Real.norm_eq_abs]

/-- Concrete non-vacuous witness of a nontrivial closed `(1, 0)`-Lipschitz graph `{0} ⊂ ℝ¹`
and a nontrivial `FamilySpace` on `Unit` whose generic elements avoid `{0}`. -/
def witnessZeroLipGraph :
    LipGraphData (C := EuclideanSpace ℝ (Fin 1)) (D := EuclideanSpace ℝ (Fin 1))
      (fun x y => x - y) 1 ({0} : Set (EuclideanSpace ℝ (Fin 1))) where
  isClosed := isClosed_singleton
  r := 0
  split := trivialEuclideanSplit 1
  θ := fun _ => 0
  θ_bound := ⟨0, fun _ _ => by simp⟩
  C_lip := 1
  C_lip_nonneg := zero_le_one
  lip_ineq := fun g₁ hg₁ g₂ hg₂ => by
    rw [mem_singleton_iff.mp hg₁, mem_singleton_iff.mp hg₂, sub_self, map_zero, norm_zero]
    exact mul_nonneg zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Concrete witness that `FamilySpace` is non-vacuous on `Q = Unit`, `C = D = Fam = ℝ¹`. -/
def witnessEuclideanFamilySpace :
    FamilySpace Unit (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) where
  diff := fun x y => x - y
  eval := fun G _ => G
  eval_continuous := continuous_fst
  baire := inferInstance
  Q₀ := ∅
  Q₀_closed := isClosed_empty
  χ₀ := fun _ => 1
  χ₀_continuous := continuous_const
  χ₀_nonneg := fun _ => zero_le_one
  χ₀_zero_iff := fun _ => by simp
  χ₀_lip := ⟨0, fun _ _ => by simp⟩
  perturb := fun sp G =>
    ⟨1, zero_lt_one, fun y => G + sp.embY y,
      (continuous_const.add (LinearMap.continuous_of_finiteDimensional sp.embY)).continuousAt,
      by simp,
      fun y₁ y₂ _ _ _ _ => by
        simp only [one_smul]
        have h : (G + sp.embY y₁) - (G + sp.embY y₂) = (G - G) + sp.embY y₁ - sp.embY y₂ := by abel
        rw [h, map_sub, map_add, sp.prY_embY, sp.prY_embY],
      fun y₁ y₂ _ _ _ _ => by
        have h : (G + sp.embY y₁) - (G + sp.embY y₂) = (G - G) + sp.embY (y₁ - y₂) := by
          rw [map_sub]; abel
        rw [h, map_add, sp.prZ_embY, add_zero],
      ⟨0, le_rfl, fun _ _ => by simp [sp.snorm_zero]⟩⟩

/-- Concrete compiled check: our main avoidance engine `isResidual_avoid_coveredByLipGraphs_all`
fires on the non-vacuous witness and shows `{x ∈ ℝ¹ | x ≠ 0}` is residual! -/
theorem witness_avoid_zero_residual :
    IsResidual {x : EuclideanSpace ℝ (Fin 1) | ∀ _ : Unit, x ∉ ({0} : Set (EuclideanSpace ℝ (Fin 1)))} :=
  isResidual_avoid_coveredByLipGraphs_all pointParamManifold witnessEuclideanFamilySpace rfl
    ⟨fun _ => {0}, fun _ => ⟨witnessZeroLipGraph⟩, fun _ hx => mem_iUnion.mpr ⟨0, hx⟩⟩

/-- Concrete compiled witness for `closed_set_deriv_one_eq_id` on `[0, 1]`. -/
theorem witness_deriv_one_id :
    (Set.Icc (0 : ℝ) 1) = Set.Icc 0 1 ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, (id : ℝ → ℝ) s = s :=
  closed_set_deriv_one_eq_id zero_lt_one (Set.Icc 0 1) Subset.rfl isClosed_Icc id
    continuousOn_id (image_id _) (fun s _ => by
      have hev : (fun s' : ℝ => (s' - s) / (s' - s)) =ᶠ[𝓝[Set.Icc 0 1 \ {s}] s] fun _ => (1 : ℝ) :=
        eventually_nhdsWithin_of_forall fun s' hs' => div_self (sub_ne_zero.mpr hs'.2)
      exact tendsto_const_nhds.congr' hev.symm)

end GenericRigidity.Witnesses
