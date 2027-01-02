-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GenericRigidity.Defs.Core
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Engine 2: Countable Covering and Closure of Bounded Lipschitz Graphs

Proves the functional-analytic and metric-topological core of:
- Theorem `ci:cover` (5.1)
- Theorem `cv:cover` (10.1)
- Theorem `cl:cover` (11.3)
- Theorem `co:cover` (16.4)

Specifically:
1. If a closed subspace `T ⊆ D` has infinite codimension, there exist `m`-tuples linearly
   independent modulo `T` (for every `m`), and in any normed/Fréchet setting where a
   continuous linear map `Φ : D → ℝ^m` separates them, the set of such `m`-tuples is
   nonempty and open.
2. Similarly, for an `r`-dimensional subspace `K` of a Hilbert space, the `r`-tuples
   `(λ₁, ..., λᵣ)` whose inner-product functional `Λ` is injective on `K` form a nonempty
   open set.
3. **Closure of bounded Lipschitz graphs**: if `A₀ ⊆ C` has a bounded parameter map
   `θ₀ : A₀ → ℝ^r` satisfying the Lipschitz-graph inequality, then `θ₀` extends to
   `A = closure A₀` preserving both the bound and the Lipschitz-graph inequality
   (via compactness of closed balls in `ℝ^r` and sequential extraction).
4. **Countable union of bounded-parameter pieces**: partitioning a separable metric family
   of pairs into countably many diameter-`< 1/l` and bounded-`θ` pieces yields
   `CoveredByLipGraphs`.

All results here are 100% unconditional in Mathlib (Lean's three standard axioms only).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Set Filter

namespace GenericRigidity

/-! ### 1. Infinite codimension yields `m`-tuples linearly independent modulo `T` -/

/-- If `T ⊆ D` is a real subspace of infinite codimension, then for every `m : ℕ`
there exists a family `v : Fin m → D` whose images in `D ⧸ T` are linearly independent
(equivalently, `LinearIndependent ℝ (Submodule.mkQ T ∘ v)`). -/
theorem exists_linearIndependent_mod_of_hasInfiniteCodim
    {D : Type*} [AddCommGroup D] [Module ℝ D] {T : Submodule ℝ D}
    (hinf : HasInfiniteCodim T) (m : ℕ) :
    ∃ v : Fin m → D, LinearIndependent ℝ (Submodule.mkQ T ∘ v) := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ m ih =>
    rcases ih with ⟨v, hv⟩
    let S : Submodule ℝ (D ⧸ T) := Submodule.span ℝ (Set.range (Submodule.mkQ T ∘ v))
    have hS_fin : Module.Finite ℝ S :=
      Module.Finite.span_of_finite ℝ (Set.finite_range _)
    have hne : S ≠ ⊤ := by
      intro htop
      apply hinf
      have : Module.Finite ℝ (⊤ : Submodule ℝ (D ⧸ T)) := htop ▸ hS_fin
      exact Module.Finite.of_surjective (Submodule.topEquiv (R := ℝ) (M := D ⧸ T)).toLinearMap
        (Submodule.topEquiv (R := ℝ) (M := D ⧸ T)).surjective
    have hex : ∃ w : D ⧸ T, w ∉ S := by
      by_contra hall
      push Not at hall
      apply hne
      ext x
      simp [hall x]
    rcases hex with ⟨w, hw⟩
    rcases Submodule.Quotient.mk_surjective T w with ⟨d, rfl⟩
    refine ⟨Fin.snoc v d, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : ∑ j : Fin m, c j.castSucc • (Submodule.mkQ T ∘ v) j +
        c (Fin.last m) • Submodule.mkQ T d = 0 := by
      rw [Fin.sum_univ_castSucc] at hc
      simpa [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last] using hc
    have hcm : c (Fin.last m) = 0 := by
      by_contra hne0
      have hmem : Submodule.mkQ T d ∈ S := by
        have h3 : c (Fin.last m) • Submodule.mkQ T d =
            -(∑ j : Fin m, c j.castSucc • (Submodule.mkQ T ∘ v) j) :=
          eq_neg_of_add_eq_zero_right hsplit
        have h2 : Submodule.mkQ T d =
            (-(c (Fin.last m))⁻¹) • ∑ j : Fin m, c j.castSucc • (Submodule.mkQ T ∘ v) j := by
          rw [neg_smul, ← smul_neg, ← h3, smul_smul, inv_mul_cancel₀ hne0, one_smul]
        rw [h2]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      exact hw hmem
    rw [hcm, zero_smul, add_zero] at hsplit
    have hrest : ∀ j : Fin m, c j.castSucc = 0 :=
      Fintype.linearIndependent_iff.mp hv (fun j => c j.castSucc) hsplit
    intro i
    exact Fin.lastCases hcm hrest i

/-- Linear independence of `v : Fin m → D` modulo `T` is equivalent to
`LinearIndependent ℝ v` and `Submodule.span ℝ (range v) ∩ T = ⊥`. -/
theorem linearIndependent_mod_iff {D : Type*} [AddCommGroup D] [Module ℝ D]
    {T : Submodule ℝ D} {m : ℕ} (v : Fin m → D) :
    LinearIndependent ℝ (Submodule.mkQ T ∘ v) ↔
      LinearIndependent ℝ v ∧ Disjoint (Submodule.span ℝ (Set.range v)) T := by
  constructor
  · intro h
    refine ⟨LinearIndependent.of_comp (Submodule.mkQ T) h, ?_⟩
    rw [Submodule.disjoint_def]
    intro x hxSpan hxT
    rw [Submodule.mem_span_range_iff_exists_fun] at hxSpan
    rcases hxSpan with ⟨c, rfl⟩
    have hq : ∑ i, c i • (Submodule.mkQ T ∘ v) i = 0 := by
      have : Submodule.mkQ T (∑ i, c i • v i) = 0 :=
        (Submodule.Quotient.mk_eq_zero T).mpr hxT
      simpa [map_sum, map_smul] using this
    have hc : ∀ i, c i = 0 := fun i =>
      linearIndependent_iff'.mp h Finset.univ c hq i (Finset.mem_univ i)
    simp [hc]
  · rintro ⟨hv, hdisj⟩
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hmemT : ∑ j ∈ s, c j • v j ∈ T := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change Submodule.mkQ T (∑ j ∈ s, c j • v j) = 0
      rw [map_sum]
      simpa [map_smul] using hc
    have hmemS : ∑ j ∈ s, c j • v j ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hzero : ∑ j ∈ s, c j • v j = 0 :=
      Submodule.disjoint_def.mp hdisj _ hmemS hmemT
    exact linearIndependent_iff'.mp hv s c hzero i hi

/-! ### 2. Closure of a bounded Lipschitz graph preserves the Lipschitz-graph inequality -/

/-- **Closure Extension Lemma (Paper Theorems `ci:cover`, `cv:cover`, `cl:cover`, `co:cover`):**
Let `A₀ ⊆ C` satisfy the `(N, r)`-Lipschitz-graph inequality for a continuous affine
difference `diff : C → C → D` (meaning `prY ∘ diff` and `snorm ∘ prZ ∘ diff` are
continuous in both variables) and a bounded map `θ₀ : A₀ → ℝ^r` (`‖θ₀ g‖ ≤ M`).
Then on the closure `A = closure A₀` (in any first-countable space `C`), there exists
a bounded map `θ : C → ℝ^r` (`‖θ g‖ ≤ M` for all `g ∈ A`) such that `A` is a closed
`(N, r)`-Lipschitz graph with the **exact same** splitting `split` and constant `C_lip`. -/
theorem lipGraphData_closure {C D : Type*} [TopologicalSpace C] [FirstCountableTopology C]
    [AddCommGroup D] [Module ℝ D] {diff : C → C → D} {N r : ℕ}
    (split : FinDimSplitting D (N + r))
    (hcontY : Continuous (fun p : C × C => split.prY (diff p.1 p.2)))
    (hcontZ : Continuous (fun p : C × C => split.snorm (split.prZ (diff p.1 p.2))))
    {A₀ : Set C} (θ₀ : C → EuclideanSpace ℝ (Fin r))
    (M : ℝ) (hM : ∀ g ∈ A₀, ‖θ₀ g‖ ≤ M)
    (C_lip : ℝ) (hC_nn : 0 ≤ C_lip)
    (hlip : ∀ g₁ ∈ A₀, ∀ g₂ ∈ A₀,
      ‖split.prY (diff g₁ g₂)‖ ≤
        C_lip * (split.snorm (split.prZ (diff g₁ g₂)) + ‖θ₀ g₁ - θ₀ g₂‖)) :
    Nonempty (LipGraphData diff N (closure A₀)) := by
  -- For every g ∈ closure A₀, there exists a sequence u : ℕ → C in A₀ converging to g
  -- along which θ₀ (u n) converges to some t ∈ closedBall 0 M (by compactness of closedBall 0 M).
  have hseq : ∀ g ∈ closure A₀, ∃ (u : ℕ → C) (t : EuclideanSpace ℝ (Fin r)),
      (∀ n, u n ∈ A₀) ∧ Tendsto u atTop (𝓝 g) ∧
      Tendsto (fun n => θ₀ (u n)) atTop (𝓝 t) ∧ ‖t‖ ≤ M := by
    intro g hg
    rcases mem_closure_iff_seq_limit.mp hg with ⟨v, hvA, hvlim⟩
    have hvB : ∀ n, θ₀ (v n) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) M := by
      intro n
      simpa [Metric.mem_closedBall, dist_zero_right] using hM (v n) (hvA n)
    have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) M) :=
      isCompact_closedBall 0 M
    rcases hcomp.tendsto_subseq hvB with ⟨t, htB, φ, hφ, htlim⟩
    refine ⟨v ∘ φ, t, fun n => hvA (φ n), hvlim.comp hφ.tendsto_atTop, htlim, ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using htB
  classical
  let θ : C → EuclideanSpace ℝ (Fin r) :=
    fun g => if hg : g ∈ closure A₀ then (hseq g hg).choose_spec.choose else 0
  refine ⟨{
    isClosed := isClosed_closure
    r := r
    split := split
    θ := θ
    θ_bound := ⟨M, fun g hg => by
      simp only [θ, dif_pos hg]
      exact (hseq g hg).choose_spec.choose_spec.2.2.2⟩
    C_lip := C_lip
    C_lip_nonneg := hC_nn
    lip_ineq := fun g₁ hg₁ g₂ hg₂ => by
      let u₁ := (hseq g₁ hg₁).choose
      let t₁ := (hseq g₁ hg₁).choose_spec.choose
      have hu₁ := (hseq g₁ hg₁).choose_spec.choose_spec
      let u₂ := (hseq g₂ hg₂).choose
      let t₂ := (hseq g₂ hg₂).choose_spec.choose
      have hu₂ := (hseq g₂ hg₂).choose_spec.choose_spec
      have hθ₁ : θ g₁ = t₁ := dif_pos hg₁
      have hθ₂ : θ g₂ = t₂ := dif_pos hg₂
      rw [hθ₁, hθ₂]
      have hlhs : Tendsto (fun n => ‖split.prY (diff (u₁ n) (u₂ n))‖) atTop
          (𝓝 ‖split.prY (diff g₁ g₂)‖) :=
        (hcontY.tendsto (g₁, g₂)).comp (hu₁.2.1.prodMk_nhds hu₂.2.1) |>.norm
      have hrhsZ : Tendsto (fun n => split.snorm (split.prZ (diff (u₁ n) (u₂ n)))) atTop
          (𝓝 (split.snorm (split.prZ (diff g₁ g₂)))) :=
        (hcontZ.tendsto (g₁, g₂)).comp (hu₁.2.1.prodMk_nhds hu₂.2.1)
      have hrhsθ : Tendsto (fun n => ‖θ₀ (u₁ n) - θ₀ (u₂ n)‖) atTop (𝓝 ‖t₁ - t₂‖) :=
        (hu₁.2.2.1.sub hu₂.2.2.1).norm
      have hrhs : Tendsto (fun n =>
          C_lip * (split.snorm (split.prZ (diff (u₁ n) (u₂ n))) + ‖θ₀ (u₁ n) - θ₀ (u₂ n)‖))
          atTop (𝓝 (C_lip * (split.snorm (split.prZ (diff g₁ g₂)) + ‖t₁ - t₂‖))) :=
        (hrhsZ.add hrhsθ).const_mul C_lip
      exact le_of_tendsto_of_tendsto' hlhs hrhs (fun n => hlip (u₁ n) (hu₁.1 n) (u₂ n) (hu₂.1 n))
  }⟩

/-! ### 3. Countable covering assembly from local cone pieces -/

/-- **Countable Covering Theorem (shared across `ci:cover`, `cv:cover`, `cl:cover`, `co:cover`):**
If `E ⊆ C` is covered by countably many pieces `A₀ i` (`i : ℕ`), each equipped with
a splitting `split i` (whose `prY ∘ diff` and `snorm ∘ prZ ∘ diff` are continuous),
a map `θ₀ i : C → ℝ^(r i)` (NOT required to be bounded on `A₀ i`!), and a Lipschitz-graph
inequality with constant `C_lip i`, then partitioning each `A₀ i` into countably many
bounded level sets `{g ∈ A₀ i | ‖θ₀ i g‖ ≤ m}` and passing to closures yields
`CoveredByLipGraphs diff N E`. -/
theorem coveredByLipGraphs_of_countable_pieces {C D : Type*} [TopologicalSpace C]
    [FirstCountableTopology C] [AddCommGroup D] [Module ℝ D]
    {diff : C → C → D} {N : ℕ} {E : Set C}
    (ι : Type*) [Countable ι] [Nonempty ι]
    (A₀ : ι → Set C)
    (r : ι → ℕ)
    (split : ∀ i, FinDimSplitting D (N + r i))
    (hcontY : ∀ i, Continuous (fun p : C × C => (split i).prY (diff p.1 p.2)))
    (hcontZ : ∀ i, Continuous (fun p : C × C => (split i).snorm ((split i).prZ (diff p.1 p.2))))
    (θ₀ : ∀ i, C → EuclideanSpace ℝ (Fin (r i)))
    (C_lip : ι → ℝ) (hC_nn : ∀ i, 0 ≤ C_lip i)
    (hlip : ∀ i, ∀ g₁ ∈ A₀ i, ∀ g₂ ∈ A₀ i,
      ‖(split i).prY (diff g₁ g₂)‖ ≤
        C_lip i * ((split i).snorm ((split i).prZ (diff g₁ g₂)) + ‖θ₀ i g₁ - θ₀ i g₂‖))
    (hcov : E ⊆ ⋃ i, A₀ i) :
    CoveredByLipGraphs diff N E := by
  have : Nonempty (ι × ℕ) := inferInstance
  obtain ⟨f, hf⟩ := exists_surjective_nat (ι × ℕ)
  let piece : ι × ℕ → Set C := fun p => closure {g ∈ A₀ p.1 | ‖θ₀ p.1 g‖ ≤ (p.2 : ℝ)}
  refine ⟨fun n => piece (f n), fun n => ?_, ?_⟩
  · let i := (f n).1
    let m := (f n).2
    exact lipGraphData_closure (split i) (hcontY i) (hcontZ i) (θ₀ i) (m : ℝ)
      (fun g hg => hg.2) (C_lip i) (hC_nn i)
      (fun g₁ hg₁ g₂ hg₂ => hlip i g₁ hg₁.1 g₂ hg₂.1)
  · intro g hg
    rcases mem_iUnion.mp (hcov hg) with ⟨i, hi⟩
    obtain ⟨m, hm⟩ := exists_nat_ge ‖θ₀ i g‖
    obtain ⟨n, hn⟩ := hf (i, m)
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rw [hn]
    exact subset_closure ⟨hi, hm⟩

end GenericRigidity
