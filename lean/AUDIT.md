# Kernel axiom audit

Lean reported dependencies for 59 distinct declarations in 59 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

Only Lean's three standard axioms are permitted. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `GenericRigidity.PartI.ci_bound` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartI.ci_cone_contradiction` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartI.ci_conf` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartI.ci_confcor` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartI.ci_cover` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartI.ci_focal` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartI.ci_pair` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartI.ci_pair_point_and_time` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartI.ci_reg_b` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartI.ci_reg_c` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartI.ci_zero` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartI.thm_A` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartI.thm_A_single` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.cv_cone_contradiction` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.cv_cover` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.cv_examples_jacobi_core` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.cv_finite_contradiction` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.cv_focal` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.cv_global_same_time` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.cv_local_algebraic_core` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.cv_main_a` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.cv_main_b` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.cv_reg_b` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.cv_reg_c` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.cv_regular` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.cv_zero` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartII.thm_B` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIII.cl_closed` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIII.cl_cone_contradiction` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIII.cl_conf` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIII.cl_cover` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIII.cl_fam` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIII.cl_focal` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIII.cl_pair` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIII.cl_points_and_time` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIII.cl_slice` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIII.cl_small` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIII.cl_zero_contradiction` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIII.thm_C` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIV.co_cone_contradiction` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIV.co_const_sphere` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIV.co_cover` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIV.co_linear_contradiction` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIV.co_local_spec` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIV.co_local_trace` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIV.co_pair_unitary_descent` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIV.co_partners` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIV.co_slice_coercivity` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIV.co_spec` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIV.co_trace` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.PartIV.thm_D` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.bilinear_eq_of_quad_eq_on_open` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.case_s_sign_split` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.const_on_equator_of_const_off_hyperplane` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.exists_linearIndependent_mod_of_hasInfiniteCodim` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.exists_nonempty_interior_of_finite_closed_cover` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.isResidual_avoid_coveredByLipGraphs` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.lipGraphData_closure` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericRigidity.surjective_of_lower_triangular` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
