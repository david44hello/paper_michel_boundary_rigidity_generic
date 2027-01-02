-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GenericRigidity.Defs.Core
public import GenericRigidity.Defs.PartI
public import GenericRigidity.Defs.PartII
public import GenericRigidity.Defs.PartIII
public import GenericRigidity.Defs.PartIV
public import GenericRigidity.Defs.Witnesses
public import GenericRigidity.Engines.GenericAvoidance
public import GenericRigidity.Engines.CountableCover
public import GenericRigidity.Engines.ConeBootstrap
public import GenericRigidity.Engines.OperatorStability
public import GenericRigidity.Engines.FocalAndAlgebra
public import GenericRigidity.Engines.ExtraGeometry
public import GenericRigidity.Parts.PartI
public import GenericRigidity.Parts.PartII
public import GenericRigidity.Parts.PartIII
public import GenericRigidity.Parts.PartIV

/-!
# Paper Statements Index

*Michel's (1981) Boundary Rigidity Conjecture Holds for Generic Metrics*
Theorem numbers as in version 1 of the paper.

This module exports named declarations corresponding to the four main theorems
(`thm:A`, `thm:B`, `thm:C`, `thm:D`), the part theorems and corollaries, and the
formalized supporting propositions and lemmas across Parts I–IV, together with the
unconditional pure-Mathlib core engines. Every declaration uses only Lean's three
standard axioms. See `README.md` and `WHAT_TO_READ.md` for the exact scope and all
explicit geometric, microlocal, and cited hypotheses.
-/

@[expose] public section

noncomputable section

open scoped Topology RealInnerProductSpace Matrix
open Set Filter MeasureTheory

namespace GenericRigidity.Paper

/-! ### Main Theorems (Introduction, pp. 2–4) -/

/-- **Main Theorem A (`thm:A`, p. 2):** Michel's conjecture for generic `Q`-families of
simple metrics in dimension `n ≥ 3`. -/
abbrev main_thm_A := @PartI.thm_A

/-- **Main Theorem A — single metric corollary (`thm:A`, p. 2):** Boundary rigid simple
metrics form a residual subset of all simple metrics (`Q = Unit`, `k = 0`). -/
abbrev main_thm_A_single := @PartI.thm_A_single

/-- **Main Theorem B (`thm:B`, p. 3):** Generic `Q`-family lens rigidity for strictly convex
boundary metrics in dimension `n ≥ 3` against all regular comparison metrics. -/
abbrev main_thm_B := @PartII.thm_B

/-- **Main Theorem C (`thm:C`, p. 3):** Generic `Q`-family marked length spectrum rigidity
for closed Anosov manifolds in dimension `n ≥ 3` (inducing `ψ` up to conjugacy; homotopic
to `id` when `M' = S, ψ = id`, with isotopy left open). -/
abbrev main_thm_C := @PartIII.thm_C

/-- **Main Theorem D (`thm:D`, p. 4):** Generic `Q`-family unitary connection rigidity on a
Hermitian bundle `E` over a closed Anosov manifold (`n ≥ 3`): (a) holonomy traces on
primitive closed geodesics determine `(E, ∇)` up to gauge; (b) under simple length spectrum,
the spectrum of `∇* ∇` with multiplicities determines `(E, ∇)` up to gauge or complex conjugation. -/
abbrev main_thm_D := @PartIV.thm_D

/-! ### Part I: Simple Metrics and Boundary Rigidity (Sections 3–5, pp. 6–13) -/

/-- **Theorem 3.1 (`ci:conf`, p. 6):** Local generic conformal boundary rigidity over `O ∩ M°`. -/
abbrev thm_3_1_ci_conf := @PartI.ci_conf

/-- **Corollary 3.2 (`ci:confcor`, p. 6):** Global generic conformal boundary rigidity. -/
abbrev cor_3_2_ci_confcor := @PartI.ci_confcor

/-- **Theorem 3.3 (`ci:pair`, p. 6):** Equivalence of finite-codimension matched variations,
all-matched tensors, and local/global boundary isometry for one pair `(g, g')`. -/
abbrev thm_3_3_ci_pair := @PartI.ci_pair

/-- **Theorem 3.3 (`ci:pair`, p. 11) — Point-to-point & time-equality core:** `ϖ = 0` and `τ = t`. -/
abbrev thm_3_3_ci_pair_core := @PartI.ci_pair_point_and_time

/-- **Lemma 4.1(b) (`ci:reg`, p. 8):** Finite-dimensionality of `K_g = {δ_g f = 0, I_g f = 0}`. -/
abbrev lem_4_1b_ci_reg := @PartI.ci_reg_b

/-- **Lemma 4.1(c) (`ci:reg`, p. 8):** Uniform stability estimate with `|Λ f|`. -/
abbrev lem_4_1c_ci_reg := @PartI.ci_reg_c

/-- **Lemma 4.2 (`ci:bound`, p. 8):** Linear bounded match map and closedness of `T ∩ C_K^∞`. -/
abbrev lem_4_2_ci_bound := @PartI.ci_bound

/-- **Proposition 4.3 (`ci:zero`, p. 9):** One-note test forces zeros of `J^{g'}`. -/
abbrev prop_4_3_ci_zero := @PartI.ci_zero

/-- **Lemma 4.4 (`ci:focal`, p. 10):** Common focal time `τ_z(t)` via projective connectedness. -/
abbrev lem_4_4_ci_focal := @PartI.ci_focal

/-- **Theorem 5.1 (`ci:cover`, p. 11):** Countable closed `(N, r)`-Lipschitz-graph cover. -/
abbrev thm_5_1_ci_cover := @PartI.ci_cover

/-- **Proposition 5.2 (`ci:cone`, p. 12):** Local Lipschitz cone inequality bootstrap contradiction. -/
abbrev prop_5_2_ci_cone := @PartI.ci_cone_contradiction

/-! ### Part II: Lens Data (Sections 6–10, pp. 15–26) -/

/-- **Theorem 6.1(a) (`cv:main`, p. 15):** Single-metric generic lens rigidity on complete sets `D`. -/
abbrev thm_6_1a_cv_main := @PartII.cv_main_a

/-- **Theorem 6.1(b) (`cv:main`, p. 15):** `Q`-family generic lens rigidity on complete sets `D`. -/
abbrev thm_6_1b_cv_main := @PartII.cv_main_b

/-- **Corollary 6.2 (`cv:regular`, p. 15):** Residual subset of `R(M)` determined by lens data. -/
abbrev cor_6_2_cv_regular := @PartII.cv_regular

/-- **Proposition 6.3 (`cv:examples`, p. 15):** Concrete Jacobi comparison & non-conjugacy proofs. -/
abbrev prop_6_3_cv_examples := @PartII.cv_examples_jacobi_core

/-- **Lemma 7.2 (`cv:finite`, p. 18):** Finiteness of `L ∩ V'_s(z) ≠ 0` along a geodesic. -/
abbrev lem_7_2_cv_finite := @PartII.cv_finite_contradiction

/-- **Lemma 7.4(b) (`cv:reg`, p. 19):** Finite-dimensionality of `K'`. -/
abbrev lem_7_4b_cv_reg := @PartII.cv_reg_b

/-- **Lemma 7.4(c) (`cv:reg`, p. 19):** Uniform stability estimate for `N_{G_i}`. -/
abbrev lem_7_4c_cv_reg := @PartII.cv_reg_c

/-- **Lemma 7.5 (`cv:bound`, p. 20):** Linear bounded match map and closedness of `T ∩ C_K^∞`. -/
abbrev lem_7_5_cv_bound := @PartI.ci_bound

/-- **Proposition 8.1 (`cv:zero`, p. 20):** One-note test for lens data. -/
abbrev prop_8_1_cv_zero := @PartII.cv_zero

/-- **Lemma 9.1 (`cv:focal`, p. 22):** Non-exceptional pair yields `V_t(z) = V'_s(z)`. -/
abbrev lem_9_1_cv_focal := @PartII.cv_focal

/-- **Lemma 9.2 (`cv:local`, p. 22):** Baire finite closed cover step + `ϖ = 0` + quadratic-cone irreducibility. -/
abbrev lem_9_2_cv_local_baire := @exists_nonempty_interior_of_finite_closed_cover
abbrev lem_9_2_cv_local_alg := @PartII.cv_local_algebraic_core

/-- **Lemma 9.3 (`cv:invariants`, p. 23):** Lower-triangular jet surjectivity for `(Δ^j Scal)_{j < N}`. -/
abbrev lem_9_3_cv_invariants_jet := @surjective_of_lower_triangular

/-- **Proposition 9.4 (`cv:global`, p. 23):** Measure-one / derivative-1 partner-time identity
and open-cone quadratic-form equality. -/
abbrev prop_9_4_cv_global_time := @PartII.cv_global_same_time
abbrev prop_9_4_cv_global_quad := @bilinear_eq_of_quad_eq_on_open

/-- **Theorem 10.1 (`cv:cover`, p. 25):** Countable closed `(N, r)`-Lipschitz-graph cover. -/
abbrev thm_10_1_cv_cover := @PartII.cv_cover

/-- **Proposition 10.2 (`cv:cone`, p. 25):** Local Lipschitz cone inequality bootstrap contradiction. -/
abbrev prop_10_2_cv_cone := @PartII.cv_cone_contradiction

/-! ### Part III: Closed Geodesics of Anosov Manifolds (Sections 11–14, pp. 28–37) -/

/-- **Theorem 11.1 (`cl:fam`, p. 28):** Relative `Q`-family Anosov marked length rigidity. -/
abbrev thm_11_1_cl_fam := @PartIII.cl_fam

/-- **Theorem 11.2 (`cl:conf`, p. 28):** Relative conformal local Anosov rigidity over `O`. -/
abbrev thm_11_2_cl_conf := @PartIII.cl_conf

/-- **Theorem 11.3 (`cl:cover`, p. 29):** Countable closed `(N, r)`-Lipschitz-graph cover. -/
abbrev thm_11_3_cl_cover := @PartIII.cl_cover

/-- **Theorem 11.4 (`cl:pair`, p. 29):** Equivalence `(a) ↔ (b) ↔ (c)` and global marked isometry. -/
abbrev thm_11_4_cl_pair := @PartIII.cl_pair

/-- **Lemma 12.1 (`cl:small`, p. 32):** Exponential-mixing variance bound `V(f, f) ≤ C b e (1 + log(b/e))`. -/
abbrev lem_12_1_cl_small := @PartIII.cl_small

/-- **Lemma 13.1 (`cl:closed`, p. 32):** Bounded linear match and closedness of `T` in `H^{-1/2}`. -/
abbrev lem_13_1_cl_closed := @PartIII.cl_closed

/-- **Proposition 13.3 (`cl:zero`, p. 33):** Finite codimension forces `DΨ J` to vanish uniquely. -/
abbrev prop_13_3_cl_zero := @PartIII.cl_zero_contradiction

/-- **Lemma 13.4 (`cl:focal`, p. 33):** Common focal time `c(v)` via projective connectedness. -/
abbrev lem_13_4_cl_focal := @PartIII.cl_focal

/-- **Proposition 13.5 (`cl:points`, p. 34):** Point map `Θ(x)` and `c = 0`. -/
abbrev prop_13_5_cl_points := @PartIII.cl_points_and_time

/-- **Lemma 14.2 (`cl:slice`, p. 35):** `dim K = dim K_{g'} = r` and slice coercivity. -/
abbrev lem_14_2_cl_slice := @PartIII.cl_slice

/-- **Proposition 14.3 (`cl:cone`, p. 35):** Local Lipschitz cone inequality bootstrap (`ρ_i ≤ ε_i^(7/8)`). -/
abbrev prop_14_3_cl_cone := @PartIII.cl_cone_contradiction

/-! ### Part IV: Unitary Connections (Sections 15–18, pp. 38–44) -/

/-- **Theorem 15.1 (`co:trace`, p. 38):** Relative `Q`-family holonomy trace rigidity. -/
abbrev thm_15_1_co_trace := @PartIV.co_trace

/-- **Theorem 15.2 (`co:spec`, p. 38):** Relative `Q`-family spectral rigidity up to conjugation. -/
abbrev thm_15_2_co_spec := @PartIV.co_spec

/-- **Theorem 15.3 (`co:local`, p. 38):** Local generic trace and spectral rigidity over `O`. -/
abbrev thm_15_3_co_local_trace := @PartIV.co_local_trace
abbrev thm_15_3_co_local_spec := @PartIV.co_local_spec

/-- **Theorem 16.1 (`co:liv`, p. 39) — CITED:** Ceki\'c–Lefeuvre [CL1, Thm 1.3] typed hypothesis. -/
abbrev thm_16_1_co_liv_cited := @PartIV.co_liv

/-- **Lemma 16.2 (`co:partners`, p. 40):** Partner existence in cases `(h)` and `(s)`. -/
abbrev lem_16_2_co_partners := @PartIV.co_partners

/-- **Theorem 16.3 (`co:pair`, p. 41):** Unitary Schur + determinant descent and Case `(s)` sign split. -/
abbrev thm_16_3_co_pair_descent := @PartIV.co_pair_unitary_descent
abbrev thm_16_3_co_pair_sign := @case_s_sign_split

/-- **Theorem 16.4 (`co:cover`, p. 41):** Countable closed `(N, r)`-Lipschitz-graph cover. -/
abbrev thm_16_4_co_cover := @PartIV.co_cover

/-- **Lemma 17.1 (`co:linear`, p. 41):** Oscillating symbol test contradiction. -/
abbrev lem_17_1_co_linear := @PartIV.co_linear_contradiction

/-- **Lemma 17.2 (`co:const`, p. 42):** Equatorial density + sphere constancy in dimension `n ≥ 3`. -/
abbrev lem_17_2_co_const_eq := @const_on_equator_of_const_off_hyperplane
abbrev lem_17_2_co_const_sphere := @PartIV.co_const_sphere

/-- **Lemma 18.1 (`co:slice`, p. 43):** Slice coercivity via Gårding + compact embedding. -/
abbrev lem_18_1_co_slice := @PartIV.co_slice_coercivity

/-- **Proposition 18.2 (`co:cone`, p. 43):** Local Lipschitz cone inequality bootstrap (`ρ_i ≤ ε_i^(3/4)`). -/
abbrev prop_18_2_co_cone := @PartIV.co_cone_contradiction

end GenericRigidity.Paper
