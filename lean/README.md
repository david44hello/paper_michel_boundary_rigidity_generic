<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization.** Of the 67 claim rows in [CLAIM_MAP.tsv](CLAIM_MAP.tsv), 59 compared theorems are proved in Lean with zero custom Lean axioms, covering six standalone analytic, topological, measure-theoretic, ODE, and Lie-algebraic engines together with abstract-context formulations of Theorems A, B, C, D and their supporting theorems, corollaries, propositions, and lemmas across Parts I–IV (plus compiled concrete non-vacuous witnesses). Eight unmapped rows—covering concrete Riemannian manifolds with boundary and Anosov geodesic flows, contact/symplectic geometry (Lemma 7.1), lens-data linearization (Lemma 7.3), microlocal wave front sets (Lemma 13.2), Ebin's gauge slice (Lemma 14.1), Hermitian line-bundle descent (Lemma 17.3), pseudodifferential/oscillatory-integral/Gårding/Duistermaat–Guillemin analysis, and the cited holonomy Livšic theorem (Theorem 16.1, Cekić–Lefeuvre 2025 Theorem 1.3)—remain outside the formalized scope or appear as explicit typed hypotheses, including steps of this paper's own geometric and microlocal proofs passed as hypotheses to the abstract main-theorem statements (listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean verified all 59 compared proofs, compiled witnesses, and supporting modules. | Passed |
| nanoda | Independent kernel checked the exported proof terms. | Passed |
| Comparator | The theorems that are proved are exactly the ones we state in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_michel_boundary_rigidity_generic/
<!-- LIVE-LINKS-END -->

# Generic Boundary, Lens, Marked Length Spectrum, and Connection Rigidity (Lean 4)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_michel_boundary_rigidity_generic).

Theorem numbers as in version 1 of the paper.

## Scope and Honest Summary

This package provides a partial Lean 4 formalization (59 compared declarations plus compiled non-vacuous witnesses in `GenericRigidity/Defs/Witnesses.lean`) of *Michel's (1981) Boundary Rigidity Conjecture Holds for Generic Metrics* (version 1).

### 1. Unconditional Pure-Mathlib Core Engines (Zero Geometric/Cited Hypotheses)

Six standalone proof modules prove core topological, measure-theoretic, functional-analytic, ODE, and Lie-algebraic arguments of the paper directly in Mathlib:

- **Generic Lipschitz-graph avoidance (`GenericRigidity/Engines/GenericAvoidance.lean`):** Hausdorff measure-zero of Lipschitz images from `ℝ^m` to `ℝ^(m+1)`, open-dense avoidance of closed `(k+1, r)`-Lipschitz graphs, and Baire residuality for smooth `Q`-families relative to a closed subset `Q₀` (`isResidual_avoid_coveredByLipGraphs`, `isResidual_avoid_coveredByLipGraphs_all`).
- **Countable covering and closure (`GenericRigidity/Engines/CountableCover.lean`):** Selection of `m`-tuples linearly independent modulo an infinite-codimension subspace (`exists_linearIndependent_mod_of_hasInfiniteCodim`), Bolzano–Weierstrass closure extension of bounded Lipschitz graphs (`lipGraphData_closure`), and countable covering assembly (`coveredByLipGraphs_of_countable_pieces`).
- **Nonlinear interpolation bootstraps (`GenericRigidity/Engines/ConeBootstrap.lean`):** Finite-dimensional unit-sphere subsequence extraction and all three nonlinear cone bootstraps (`bootstrap_partI_II` for Propositions 5.2 and 10.2; `bootstrap_partIII` yielding `ρ_i ≤ ε_i^(7/8)` for Proposition 14.3; `bootstrap_partIV` yielding `ρ_i ≤ ε_i^(3/4)` for Proposition 18.2).
- **Operator stability, slices, and exponential mixing (`GenericRigidity/Engines/OperatorStability.lean`):** Riesz finite-dimensionality of `ker(id + R)` for compact `R` (Lemmas 4.1(b), 7.4(b)), uniform stability with kernel functionals `Λ` (Lemmas 4.1(c), 7.4(c)), orthogonal linear match maps and closedness (Lemmas 4.2, 7.5, 13.1), slice projection isomorphism and coercivity (Lemma 14.2), and the full exponential-mixing variance bound `|∫ f| ≤ e` and `V(f, f) ≤ C b e (1 + log(b / e))` (Lemma 12.1).
- **Focal constancy, algebraic rigidity, measure-one step, ODE comparison, and unitary descent (`GenericRigidity/Engines/FocalAndAlgebra.lean`, `GenericRigidity/Engines/ExtraGeometry.lean`):**
  - Finite-codimension unit-max linear combinations, pigeonhole subsequence extraction, and oscillatory asymptotic contradictions (Propositions 4.3, 8.1, 13.3, Lemma 17.1).
  - D'Ambrosio's projective-space focal constancy (Lemmas 4.4, 13.4) and finite-union-of-proper-subspaces lemma (Lemma 9.1).
  - Point-to-point symmetry `ϖ = 0`, oddness `τ = t` / `c = 0`, Baire finite closed cover step, and quadratic-cone irreducibility in dimension `n ≥ 3` (Theorem 3.3, Lemma 9.2, Proposition 13.5, Theorem 11.4).
  - Lower-triangular jet surjectivity (Lemma 9.3), symmetric bilinear form equality on open sets, and the full Lebesgue-measure / derivative-1 identity `Σ = [0, ℓ]` and `τ = id` (Proposition 9.4 Steps 2–3).
  - Concrete concave Jacobi conjugate-point comparison and nonnegative Jacobi ODE non-conjugacy (Proposition 6.3(c),(d),(e)).
  - Equatorial sphere density and sphere constancy for `n ≥ 3` (Lemma 17.2), Schur commutant of skew-Hermitian matrices, connected root-of-unity descent, and Case `(s)` eigenvalue sign splitting `s = ±1` (Theorem 16.3), plus Gårding + compact-embedding slice coercivity (Lemma 18.1).

### 2. Abstract-Context Formulations of Main and Part Theorems & Explicit Hypotheses

The main theorems (`thm_A`, `thm_A_single`, `thm_B`, `thm_C`, `thm_D`) and part theorems (`ci_conf`, `ci_confcor`, `ci_pair`, `ci_cover`, `cv_main_a`, `cv_main_b`, `cv_regular`, `cv_cover`, `cl_fam`, `cl_conf`, `cl_pair`, `cl_cover`, `co_trace`, `co_spec`, `co_local_trace`, `co_local_spec`, `co_cover`, `co_partners`) are proved over abstract geometric contexts (`SimpleMetricContext`, `LensMetricContext`, `AnosovContext`, `ConnectionContext`) with explicit typed hypotheses rather than concrete Riemannian manifolds. In particular, this package takes the following external results and own geometric/microlocal proof steps of the paper as explicit hypotheses (zero custom Lean axioms):

- **Cited literature inputs:** Stefanov–Uhlmann [SU1, SU2, SU4, SU09] (F1)–(F3) normal-operator parametrices (`SUOperatorInputs`), Lassas–Sharafutdinov–Uhlmann [LSU] boundary determination, Croke–Dairbekov–Sharafutdinov [CDS] solenoidal gauge, Cekić–Lefeuvre [CL1, Theorem 1.3] holonomy Livšic theorem (Theorem 16.1, `CekicLefeuvreLivsicInput`), Duistermaat–Guillemin [DG] trace formula, and standard Anosov/microlocal/Sobolev inputs (A1)–(A7), Ebin's slice theorem, and Gårding's inequality.
- **Own geometric and microlocal steps of this paper passed as hypotheses or outside scope:** Concrete Riemannian-manifold and Fréchet-space instantiation of the four ambient contexts (`SimpleMetricContext`, `LensMetricContext`, `AnosovContext`, `ConnectionContext`, `FamilySpace.perturb`, `FamilySpace.baire`, `CompactParamManifold`); linking the individually proved engines through geodesic-flow, Jacobi-field, stationary/non-stationary phase (`OneNoteData.pairing_est`), wave-front (`hwf_contradict`), pseudodifferential symbol (`hest`), nonlinear cone/weak-limit (`hest`, `hslice`, `hinterp`, `hweak_match`), coercivity/Gårding (`hcoer_orth`, `hgarding`), and mixing/sub-action (`hsub_pos`, `hcorr_bdd1`, `hcorr_bdd2`) estimates into `CoveredByLipGraphs`, `PairFiniteCodim → IsometricOver` (`h_a_to_c`, `h_c_to_b`), open-denseness of `InvariantsImmersion` (`hinv_od`), `cv:global` manifold completion (`hglobal`), and `RigidOver wholeManifold → MarkedRigid` (`hwhole_marked`); and the unformalized geometric/microlocal lemmas Lemma 7.1 (`cv:forms`), Lemma 7.3 (`cv:lin`), Lemma 13.2 (`cl:wf`), Lemma 14.1 (`cl:gauge`), and Lemma 17.3 (`co:line`), together with boundary smoothness parts `ci:reg(a)`, `cv:reg(a)`, and the concrete manifold constructions of Proposition 6.3(a),(b).

For a complete row-by-row map of all 67 claims (59 compared declarations and 8 unmapped/cited foundation rows), see [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and the reading guide [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to Verify

Install `elan` (which automatically installs the Lean toolchain pinned in `lean-toolchain`), then run from this `lean/` directory:

```bash
./scripts/check.sh && lake --no-cache comparator --config=comparator.json
```

Expected final output:

```text
PASS Build, source scan and mapped declaration audit.
...
Your solution is okay!
```

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See `LICENSE`.
