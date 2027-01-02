# What to Read

This guide explains the structure, scope, explicit assumptions, and verification checks of the Lean 4 formalization for *Michel's (1981) Boundary Rigidity Conjecture Holds for Generic Metrics* (version 1).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## File Map

| File | Role |
| --- | --- |
| `GenericRigidity/Defs/Core.lean` | Core shared definitions (`IsResidual`, `HasFiniteCodim`, `HasInfiniteCodim`, `CompactParamManifold`, `FinDimSplitting`, `LipGraphData`, `CoveredByLipGraphs`, `FamilySpace`). |
| `GenericRigidity/Defs/PartI.lean` .. `PartIV.lean` | Abstract geometric contexts (`SimpleMetricContext`, `LensMetricContext`, `AnosovContext`, `ConnectionContext`), Stefanov–Uhlmann operator interface (`SUOperatorInputs`), one-note pairing interface (`OneNoteData`), and cited Cekić–Lefeuvre Livšic input (`CekicLefeuvreLivsicInput`). |
| `GenericRigidity/Defs/Witnesses.lean` | Compiled concrete non-vacuous witnesses instantiating `CompactParamManifold` (`Q = Unit`, `Q = [0, 1]`), `FinDimSplitting`, `LipGraphData`, `FamilySpace`, `isResidual_avoid_coveredByLipGraphs`, and `closed_set_deriv_one_eq_id`. |
| `GenericRigidity/Engines/GenericAvoidance.lean` | Unconditional pure-Mathlib Baire + Hausdorff measure-zero avoidance of countable closed `(k+1, r)`-Lipschitz graphs by smooth `Q`-families. |
| `GenericRigidity/Engines/CountableCover.lean` | Unconditional linear-algebraic transverse selection (`exists_linearIndependent_mod_of_hasInfiniteCodim`), Bolzano–Weierstrass closure extension (`lipGraphData_closure`), and countable covering assembly (`coveredByLipGraphs_of_countable_pieces`). |
| `GenericRigidity/Engines/ConeBootstrap.lean` | Unconditional unit-sphere subsequence extraction and all three nonlinear interpolation bootstraps (`bootstrap_partI_II`, `bootstrap_partIII`, `bootstrap_partIV`). |
| `GenericRigidity/Engines/OperatorStability.lean` | Unconditional compact-operator kernel finite-dimensionality, uniform stability estimates, orthogonal linear match maps, slice projection isomorphism and coercivity, and exponential-mixing variance bound (`mixing_variance_bound_core`). |
| `GenericRigidity/Engines/FocalAndAlgebra.lean` | Unconditional finite-codimension linear combinations, oscillatory asymptotic contradictions, D'Ambrosio's projective focal constancy, finite-union-of-subspaces lemma, `ϖ = 0`, oddness `τ = t`, quadratic-cone irreducibility (`n ≥ 3`), Lebesgue measure / derivative-1 identity (`closed_set_deriv_one_eq_id`), Schur commutant of `u(r)`, connected root-of-unity descent, and concrete Jacobi ODE comparisons. |
| `GenericRigidity/Engines/ExtraGeometry.lean` | Unconditional Baire finite closed-cover interior lemma, symmetric bilinear form equality on open sets, lower-triangular jet surjectivity, equatorial sphere density (`n ≥ 3`), and Case `(s)` eigenvalue sign splitting `s = ±1`. |
| `GenericRigidity/Parts/PartI.lean` .. `PartIV.lean` | Paper-numbered theorems, corollaries, propositions, and lemmas for Parts I–IV built on the six engines and abstract contexts. |
| `GenericRigidity/Paper/Statements.lean` | Index exporting named aliases for the paper's numbered statements. |
| `RegistryChallenge.lean` | Standalone challenge module importing Mathlib only, declaring all definitions and the 59 compared theorem statements with open `sorry` proof bodies. |
| `RegistrySolution.lean` | Solution module importing `GenericRigidity` with zero `sorry` and zero custom axioms. |
| `comparator.json` | Machine-checkable Comparator specification listing all 59 compared theorems and permitted standard axioms. |
| `CLAIM_MAP.tsv` | Complete 67-row table mapping all 59 compared declarations and 8 unmapped/cited foundation rows to version 1 of the paper. |
| `PrintAxioms.lean` | Axiom-printing script checking all 59 compared theorems plus two compiled witnesses. |
| `scripts/check.sh`, `scripts/audit.py` | Reproducible build, source-scan, and declaration-audit scripts. |

## What Is Proved vs. What Is Assumed or Outside Scope

1. **Unconditional core engines (zero geometric or cited hypotheses):** All theorems in `Engines/GenericAvoidance.lean`, `Engines/CountableCover.lean`, `Engines/ConeBootstrap.lean`, `Engines/OperatorStability.lean`, `Engines/FocalAndAlgebra.lean`, and `Engines/ExtraGeometry.lean` — as well as the standalone algebraic, analytic, ODE, measure-theoretic, and Lie-algebraic results in `Parts/` (`ci_bound`, `ci_focal`, `ci_pair_point_and_time`, `cv_finite_contradiction`, `cv_focal`, `cv_local_algebraic_core`, `cv_global_same_time`, `cv_examples_jacobi_core`, `cl_small`, `cl_closed`, `cl_focal`, `cl_points_and_time`, `cl_slice`, `co_const_sphere`, `co_pair_unitary_descent`, `co_slice_coercivity`) — are proved directly from Mathlib using only Lean's three standard axioms.
2. **Typed literature and oscillatory/operator inputs:** Lemmas `ci_reg_b`/`ci_reg_c` and `cv_reg_b`/`cv_reg_c` take the Stefanov–Uhlmann compact parametrix properties `(F1)–(F2)` via `SUOperatorInputs`. Propositions `ci_zero` and `cv_zero` take the stationary/non-stationary phase pairing bound via `OneNoteData`. Lemma `co_partners` takes Theorem 16.1 (`co:liv`, Cekić–Lefeuvre 2025 Theorem 1.3) and the Duistermaat–Guillemin trace formula via `CekicLefeuvreLivsicInput` (never as a Lean `axiom`).
3. **Abstract-context main theorems and own geometric/microlocal proof steps:** Because Mathlib (v4.37.1) does not currently provide smooth Riemannian manifolds with boundary, geodesic flows, normal Jacobi fields, microlocal wavefront sets, Anosov dynamics, Ebin's slice theorem, or Hermitian-bundle connection Laplacians, the main theorems (`thm_A`, `thm_A_single`, `thm_B`, `thm_C`, `thm_D`) and their covering/pair wrappers (`ci_pair`, `ci_cover`, `ci_conf`, `ci_confcor`, `cv_main_a`, `cv_main_b`, `cv_regular`, `cv_cover`, `cl_pair`, `cl_cover`, `cl_conf`, `cl_fam`, `co_cover`, `co_local_trace`, `co_local_spec`, `co_trace`, `co_spec`) are formulated over abstract contexts and take intermediate geometric/microlocal conclusions of this paper (such as `CoveredByLipGraphs`, `PairFiniteCodim → IsometricOver`, open-denseness of `InvariantsImmersion`, and manifold completion in `cv:global`) as explicit hypotheses. Five geometric/microlocal lemmas (Lemmas 7.1, 7.3, 13.2, 14.1, 17.3), boundary smoothness (`ci:reg(a)`, `cv:reg(a)`), and the concrete manifold constructions in Proposition 6.3(a),(b) are outside the formalized scope.

## Verification Checks

- **Lean 4 (`v4.37.1`):** Builds `GenericRigidity`, `RegistrySolution`, and `RegistryChallenge` with zero errors, zero custom axioms, and zero `sorry` outside the 59 open targets of `RegistryChallenge.lean`.
- **Comparator:** Verifies that all 59 declarations in `RegistrySolution` have types matching the standalone Mathlib-only statements in `RegistryChallenge` and depend only on Lean's three standard axioms. (Comparator verifies statement identity between the Lean challenge and solution files; correspondence with the printed paper is documented in `CLAIM_MAP.tsv` and checked by human/text readers.)
- **nanoda:** Independently type-checks the exported proof terms produced by Comparator (verified with both the bundled and standalone `0.4.32` checkers, alongside additional independent kernel checks).
