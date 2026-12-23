module
-- SPDX-License-Identifier: Apache-2.0

import Solution

/-!
# Strict Axiom Allowlist Audit

Every exported theorem in `Catalytic.Solution` (and every non-vacuity witness in
`Catalytic.NonVacuity`) must depend ONLY on a subset of the three standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.
No unproven placeholders, no compiler-trusted reduction, and no custom axioms are permitted.
-/

#print axioms Catalytic.Solution.t1_digit_sum_dichotomy
#print axioms Catalytic.Solution.t1a_two_access_frobenius_collapse
#print axioms Catalytic.Solution.t1b_f2_saturation
#print axioms Catalytic.Solution.t1c_impossibility_threshold
#print axioms Catalytic.Solution.t1d_vinciguerra_recovery
#print axioms Catalytic.Solution.t1e_extension_field_separation
#print axioms Catalytic.Solution.t1s_pass2_ring_soundness
#print axioms Catalytic.Solution.t1es_pass2_gf4_soundness
#print axioms Catalytic.Solution.t1sc_pass2_ring_equiv
#print axioms Catalytic.Solution.t1esc_pass2_gf4_equiv
#print axioms Catalytic.Solution.t2_bilinear_frobenius_collapse
#print axioms Catalytic.Solution.t2b_distinct_operand_frobenius
#print axioms Catalytic.Solution.t3a_three_reg_5call_x7
#print axioms Catalytic.Solution.t3b_three_reg_6call_x9
#print axioms Catalytic.Solution.t3c_three_reg_7call_x11
#print axioms Catalytic.Solution.t3d_three_reg_8call_x13
#print axioms Catalytic.Solution.t3e_exponent_chain
#print axioms Catalytic.Solution.t3f_global_integer_optimality
#print axioms Catalytic.Solution.t3g_three_reg_9call_x15
#print axioms Catalytic.Solution.t3h_four_reg_powering
#print axioms Catalytic.Solution.t3i_streaming_frequency_moment
#print axioms Catalytic.Solution.t4_balanced_multilinear_product
#print axioms Catalytic.Solution.t5a_extension_field_passive2_iff
#print axioms Catalytic.Solution.t5b_subgroup_collapse_bound
#print axioms Catalytic.Solution.t5c_gf9_subgroup_collapse_witness
#print axioms Catalytic.Solution.t6a_trotter_bounce_closed_loop
#print axioms Catalytic.Solution.t6b_four_reg_6call_x13
#print axioms Catalytic.Solution.t6c_four_reg_exponent_shatter
#print axioms Catalytic.Solution.t6d_five_reg_powering_sub070
#print axioms Catalytic.Solution.t7a_three_reg_trotter_quad_family
#print axioms Catalytic.Solution.t7b_noncomm_sym_lift_matrix_pow13
#print axioms Catalytic.Solution.t7c_noncomm_mat_powering_all_N
#print axioms Catalytic.Solution.t8a_charP_three_reg_3call_frobenius_sum
#print axioms Catalytic.Solution.t8b_charP_hypercube_weight_k
#print axioms Catalytic.Solution.t8c_ben_or_cleve_three_reg_ncring
#print axioms Catalytic.Solution.t9a_catalytic_reversible_bijection
#print axioms Catalytic.Solution.t9b_quantum_catalytic_phase_kickback
#print axioms Catalytic.Solution.t9c_quantum_clifford_separation
#print axioms Catalytic.Solution.t10a_char0_two_reg_dichotomy
#print axioms Catalytic.Solution.t10b_pass2k_alg_equiv
#print axioms Catalytic.Solution.t10c_char0_two_reg_literal_alg
#print axioms Catalytic.Solution.t11a_uniform_three_reg_all_t
#print axioms Catalytic.Solution.t11b_three_beats_two_all_t
#print axioms Catalytic.Solution.t12a_four_reg_4call_x7_char_ne_2_3
#print axioms Catalytic.Solution.t12b_weighted_simplex_barrier
#print axioms Catalytic.Solution.t12c_trotter_optimality_all_r_ge_5
#print axioms Catalytic.Solution.t13a_noncomm_cook_mertz_diff
#print axioms Catalytic.Solution.t13b_true_noncomm_mat_powN_quad
#print axioms Catalytic.Solution.prove_all_catalytic_theorems
#print axioms Catalytic.NonVacuity.nonvac_all_hypotheses
