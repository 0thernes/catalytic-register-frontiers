module
-- SPDX-License-Identifier: Apache-2.0

public import Challenge
public import Catalytic

/-!
# Verified Solutions to All 48 Formalized Theorems (`T1`–`T13`, Corollaries, Bridges, and `v2.0.0`/`v3.0.0` Frontiers)

All proofs are kernel-checked in pure Lean 4.35.0 with zero external dependencies and only the three standard Lean axioms.
-/

namespace Catalytic.Solution

open Catalytic.Challenge

public theorem t1_digit_sum_dichotomy : T1_DigitSumDichotomy :=
  fun p t hp ht f => rp_pass_two_iff p t hp ht f

public theorem t1a_two_access_frobenius_collapse : T1a_TwoAccessFrobeniusCollapse :=
  fun p m hp => char_p_two_access_unbounded_degree p m hp

public theorem t1b_f2_saturation : T1b_F2Saturation :=
  fun t => char_2_two_reg_x3_impossible t

public theorem t1c_impossibility_threshold : T1c_ImpossibilityThreshold :=
  fun p d t hp hd ht hs => char_p_impossibility_threshold p d t hp hd ht hs

public theorem t1d_vinciguerra_recovery : T1d_VinciguerraRecovery :=
  fun p d t hp hd2 hdp ht => char_p_large_recovers_vinciguerra_thm35 p d t hp hd2 hdp ht

public theorem t1e_extension_field_separation : T1e_ExtensionFieldSeparation :=
  ⟨gf4_x5_in_3_accesses, gf4_x5_not_in_2_accesses,
   gf4_x3_in_4_accesses, gf4_x3_not_in_3_accesses,
   gf4_x7_impossible_all_t⟩

public theorem t1s_pass2_ring_soundness : T1s_Pass2RingSoundness :=
  ⟨fun R _ _ hchar prog D hD o u x =>
     Pass2Prog.execRing_eq_evalState2 (R := R) hchar prog D hD o u x,
   fun _ _ _ hclean R _ hchar o u x =>
     pass2_clean_implies_ring_exec hclean R hchar o u x⟩

public theorem t1es_pass2_gf4_soundness : T1es_Pass2GF4Soundness :=
  ⟨fun R _ φ prog D hD o u x =>
     Pass2GF4Prog.execAlg_eq_evalState2GF4 (R := R) φ prog D hD o u x,
   fun _ _ hclean R _ φ o u x =>
     pass2gf4_clean_implies_alg_exec hclean R φ o u x⟩

public theorem t1sc_pass2_ring_equiv : T1sc_Pass2RingEquiv :=
  ⟨fun _ hp prog f => pass2_clean_iff_ring_exec hp prog f,
   fun p t hp ht f => rp_pass_two_literal_ring_iff p t hp ht f⟩

public theorem t1esc_pass2_gf4_equiv : T1esc_Pass2GF4Equiv :=
  fun prog f => pass2gf4_clean_iff_alg_exec prog f

public theorem t2_bilinear_frobenius_collapse : T2_BilinearFrobeniusCollapse :=
  fun k hk =>
    ⟨frobBilinProg_accesses k hk,
     frobBilinProg_bilinOps k hk,
     frobBilinProg_valid k hk,
     fun R _ x init => frobBilinProg_clean (R := R) k hk x init⟩

public theorem t2b_distinct_operand_frobenius : T2b_DistinctOperandFrobenius :=
  fun k hk =>
    ⟨frobDistinctProg_accesses k hk,
     frobDistinctProg_valid k hk,
     fun R _ x init => frobDistinctProg_clean (R := R) k hk x init⟩

public theorem t3a_three_reg_5call_x7 : T3a_ThreeReg5CallX7 :=
  fun R _ inv576 hinv => three_reg_5call_x7 (R := R) inv576 hinv

public theorem t3b_three_reg_6call_x9 : T3b_ThreeReg6CallX9 :=
  fun R _ invD hinv => three_reg_6call_x9 (R := R) invD hinv

public theorem t3c_three_reg_7call_x11 : T3c_ThreeReg7CallX11 :=
  fun R _ invD hinv => three_reg_7call_x11 (R := R) invD hinv

public theorem t3d_three_reg_8call_x13 : T3d_ThreeReg8CallX13 :=
  fun R _ invD hinv => three_reg_8call_x13 (R := R) invD hinv

public theorem t3e_exponent_chain : T3e_ExponentChain :=
  exponent_strict_improvement_chain

public theorem t3f_global_integer_optimality : T3f_GlobalIntegerOptimality :=
  exponent_global_integer_optimality

public theorem t3g_three_reg_9call_x15 : T3g_ThreeReg9CallX15 :=
  fun R _ invD hinv => three_reg_9call_x15 (R := R) invD hinv

public theorem t3h_four_reg_powering : T3h_FourRegPowering :=
  ⟨fun R _ N hN invD8 invF12 invFL hD8 hF12 hFL =>
     four_reg_powering_x13 (R := R) N hN invD8 invF12 invFL hD8 hF12 hFL,
   fun R _ N hN invF6 invFL hF6 hFL =>
     four_reg_powering_x7 (R := R) N hN invF6 invFL hF6 hFL⟩

public theorem t3i_streaming_frequency_moment : T3i_StreamingFrequencyMoment :=
  fun R _ n D hD invD8 invF12 invFL hD8 hF12 hFL =>
    four_reg_streaming_moment_x13 (R := R) n D hD invD8 invF12 invFL hD8 hF12 hFL

public theorem t4_balanced_multilinear_product : T4_BalancedMultilinearProduct :=
  fun k target sign pool offset hsign hpool hnd =>
    ⟨by rw [balancedProdProg_length k target sign pool offset hpool]; exact balancedOpCount_formula k,
     designatedRegs_length_le k target pool,
     fun op hop => ⟨balancedProdProg_strictValid k target sign pool offset hsign hpool hnd op hop,
                    balancedProdProg_usesOnly k target sign pool offset op hop⟩,
     fun R _ xs st => balancedProdProg_clean (R := R) k target sign pool offset hpool hnd xs st⟩

public theorem t5a_extension_field_passive2_iff : T5a_ExtensionFieldPassive2Iff :=
  fun K p q _ d hd => extension_field_passive2_iff (K := K) (p := p) (q := q) d hd

public theorem t5b_subgroup_collapse_bound : T5b_SubgroupCollapseBound :=
  fun K p q _ m d hm hdvd hd hsep => subgroup_collapse_bound (K := K) (p := p) (q := q) m d hm hdvd hd hsep

public theorem t5c_gf9_subgroup_collapse_witness : T5c_GF9SubgroupCollapseWitness :=
  gf9_subgroup_collapse_witness

public theorem t6a_trotter_bounce_closed_loop : T6a_TrotterBounceClosedLoop :=
  fun R _ a m hm invM hinv x P => trotter_bounce_closed_loop (R := R) a m hm invM hinv x P

public theorem t6b_four_reg_6call_x13 : T6b_FourReg6CallX13 :=
  fun R _ invD hinv => four_reg_6call_x13 (R := R) invD hinv

public theorem t6c_four_reg_exponent_shatter : T6c_FourRegExponentShatter :=
  four_reg_exponent_shatter

public theorem t6d_five_reg_powering_sub070 : T6d_FiveRegPoweringSub070 :=
  fun R _ N hN invD46 invF12 invFL hD46 hF12 hFL =>
    five_reg_powering_sub070 (R := R) N hN invD46 invF12 invFL hD46 hF12 hFL

public theorem t7a_three_reg_trotter_quad_family : T7a_ThreeRegTrotterQuadFamily :=
  fun R _ => three_reg_trotter_quad_family (R := R)

public theorem t7b_noncomm_sym_lift_matrix_pow13 : T7b_NoncommSymLiftMatrixPow13 :=
  ⟨matrix_lift_quad_register_count,
   fun b R M _ _ invF13 hF13 a e =>
     noncomm_sym_lift_matrix_pow13 (b := b) (R := R) (M := M) invF13 hF13 a e⟩

public theorem t7c_noncomm_mat_powering_all_N : T7c_NoncommMatPoweringAllN :=
  fun m R _ A N hN invD46 invF12 invFL hD46 hF12 hFL =>
    noncomm_mat_powering_all_N (m := m) (R := R) A N hN invD46 invF12 invFL hD46 hF12 hFL

public theorem t8a_charP_three_reg_3call_frobenius_sum : T8a_CharPThreeReg3CallFrobeniusSum :=
  fun R _ p hp hchar a b => charP_three_reg_3call_frobenius_sum (R := R) (p := p) hp hchar a b

public theorem t8b_charP_hypercube_weight_k : T8b_CharPHypercubeWeightK :=
  fun R _ p hp hchar k es => charP_hypercube_weight_k (R := R) (p := p) hp hchar k es

public theorem t8c_ben_or_cleve_three_reg_ncring : T8c_BenOrCleveThreeRegNCRing :=
  fun M _ k dst ctrl aux offset pos hdc hda hca =>
    ⟨bocProdProg_length k dst ctrl aux offset pos,
     bocProdProg_valid k dst ctrl aux offset pos hdc hda hca,
     fun xs st => ben_or_cleve_three_reg_ncring (M := M) k dst ctrl aux offset pos hdc hda hca xs st⟩

public theorem t9a_catalytic_reversible_bijection : T9a_CatalyticReversibleBijection :=
  fun R _ => catalytic_reversible_bijection (R := R)

public theorem t9b_quantum_catalytic_phase_kickback : T9b_QuantumCatalyticPhaseKickback :=
  fun R W C _ _ χ f U U_inv hU hL hR =>
    quantum_catalytic_phase_kickback (R := R) (W := W) (C := C) χ f U U_inv hU hL hR

public theorem t9c_quantum_clifford_separation : T9c_QuantumCliffordHierarchySeparation :=
  quantum_clifford_hierarchy_catalytic_separation

public theorem t10a_char0_two_reg_dichotomy : T10a_Char0TwoRegDichotomy :=
  fun K _ t ht f => rp_pass_two_char0_iff (K := K) t ht f

public theorem t10b_pass2k_alg_equiv : T10b_Pass2KAlgEquiv :=
  fun K _ prog f => pass2k_clean_iff_alg_exec (K := K) prog f

public theorem t10c_char0_two_reg_literal_alg : T10c_Char0TwoRegLiteralAlg :=
  fun K _ t ht f => rp_pass_two_char0_literal_alg_iff (K := K) t ht f

public theorem t11a_uniform_three_reg_all_t : T11a_UniformThreeRegAllT :=
  fun K _ t ht => uniform_three_reg_all_t (K := K) t ht

public theorem t11b_three_beats_two_all_t : T11b_ThreeBeatsTwoAllT :=
  fun K _ t ht => three_beats_two_all_t (K := K) t ht

public theorem t12a_four_reg_4call_x7_char_ne_2_3 : T12a_FourReg4CallX7CharNe23 :=
  fun R _ inv486 hinv => four_reg_4call_x7_char_ne_2_3 (R := R) inv486 hinv

public theorem t12b_weighted_simplex_barrier : T12b_WeightedSimplexBarrier :=
  ⟨fun ds hpos t D ht hdim => weighted_dimension_degree_ceiling ds hpos t D ht hdim,
   r4_weighted_dimension_barrier⟩

public theorem t12c_trotter_optimality_all_r_ge_5 : T12c_TrotterOptimalityAllRGe5 :=
  fun r t hr ht => trotter_bounce_all_r_ge_5_optimal_at_4 r t hr ht

public theorem t13a_noncomm_cook_mertz_diff : T13a_NoncommCookMertzDiff :=
  fun M _ ys hcomm u =>
    ⟨fun m hm => multiDiffNC_pow_zero (M := M) m ys hm u,
     multiDiffNC_pow (M := M) ys hcomm u⟩

public theorem t13b_true_noncomm_mat_powN_quad : T13b_TrueNoncommMatPowNQuad :=
  fun m hm R _ N hN invD8 invF13 invFL hD8 hF13 hFL =>
    true_noncomm_mat_powN_quad (m := m) hm (R := R) N hN invD8 invF13 invFL hD8 hF13 hFL

/-- Single master conjunction bundling all 48 verified theorems for one-shot external kernel export. -/
public theorem prove_all_catalytic_theorems :
    T1_DigitSumDichotomy ∧
    T1a_TwoAccessFrobeniusCollapse ∧
    T1b_F2Saturation ∧
    T1c_ImpossibilityThreshold ∧
    T1d_VinciguerraRecovery ∧
    T1e_ExtensionFieldSeparation ∧
    T1s_Pass2RingSoundness ∧
    T1es_Pass2GF4Soundness ∧
    T1sc_Pass2RingEquiv ∧
    T1esc_Pass2GF4Equiv ∧
    T2_BilinearFrobeniusCollapse ∧
    T2b_DistinctOperandFrobenius ∧
    T3a_ThreeReg5CallX7 ∧
    T3b_ThreeReg6CallX9 ∧
    T3c_ThreeReg7CallX11 ∧
    T3d_ThreeReg8CallX13 ∧
    T3e_ExponentChain ∧
    T3f_GlobalIntegerOptimality ∧
    T3g_ThreeReg9CallX15 ∧
    T3h_FourRegPowering ∧
    T3i_StreamingFrequencyMoment ∧
    T4_BalancedMultilinearProduct ∧
    T5a_ExtensionFieldPassive2Iff ∧
    T5b_SubgroupCollapseBound ∧
    T5c_GF9SubgroupCollapseWitness ∧
    T6a_TrotterBounceClosedLoop ∧
    T6b_FourReg6CallX13 ∧
    T6c_FourRegExponentShatter ∧
    T6d_FiveRegPoweringSub070 ∧
    T7a_ThreeRegTrotterQuadFamily ∧
    T7b_NoncommSymLiftMatrixPow13 ∧
    T7c_NoncommMatPoweringAllN ∧
    T8a_CharPThreeReg3CallFrobeniusSum ∧
    T8b_CharPHypercubeWeightK ∧
    T8c_BenOrCleveThreeRegNCRing ∧
    T9a_CatalyticReversibleBijection ∧
    T9b_QuantumCatalyticPhaseKickback ∧
    T9c_QuantumCliffordHierarchySeparation ∧
    T10a_Char0TwoRegDichotomy ∧
    T10b_Pass2KAlgEquiv ∧
    T10c_Char0TwoRegLiteralAlg ∧
    T11a_UniformThreeRegAllT ∧
    T11b_ThreeBeatsTwoAllT ∧
    T12a_FourReg4CallX7CharNe23 ∧
    T12b_WeightedSimplexBarrier ∧
    T12c_TrotterOptimalityAllRGe5 ∧
    T13a_NoncommCookMertzDiff ∧
    T13b_TrueNoncommMatPowNQuad :=
  ⟨t1_digit_sum_dichotomy,
   t1a_two_access_frobenius_collapse,
   t1b_f2_saturation,
   t1c_impossibility_threshold,
   t1d_vinciguerra_recovery,
   t1e_extension_field_separation,
   t1s_pass2_ring_soundness,
   t1es_pass2_gf4_soundness,
   t1sc_pass2_ring_equiv,
   t1esc_pass2_gf4_equiv,
   t2_bilinear_frobenius_collapse,
   t2b_distinct_operand_frobenius,
   t3a_three_reg_5call_x7,
   t3b_three_reg_6call_x9,
   t3c_three_reg_7call_x11,
   t3d_three_reg_8call_x13,
   t3e_exponent_chain,
   t3f_global_integer_optimality,
   t3g_three_reg_9call_x15,
   t3h_four_reg_powering,
   t3i_streaming_frequency_moment,
   t4_balanced_multilinear_product,
   t5a_extension_field_passive2_iff,
   t5b_subgroup_collapse_bound,
   t5c_gf9_subgroup_collapse_witness,
   t6a_trotter_bounce_closed_loop,
   t6b_four_reg_6call_x13,
   t6c_four_reg_exponent_shatter,
   t6d_five_reg_powering_sub070,
   t7a_three_reg_trotter_quad_family,
   t7b_noncomm_sym_lift_matrix_pow13,
   t7c_noncomm_mat_powering_all_N,
   t8a_charP_three_reg_3call_frobenius_sum,
   t8b_charP_hypercube_weight_k,
   t8c_ben_or_cleve_three_reg_ncring,
   t9a_catalytic_reversible_bijection,
   t9b_quantum_catalytic_phase_kickback,
   t9c_quantum_clifford_separation,
   t10a_char0_two_reg_dichotomy,
   t10b_pass2k_alg_equiv,
   t10c_char0_two_reg_literal_alg,
   t11a_uniform_three_reg_all_t,
   t11b_three_beats_two_all_t,
   t12a_four_reg_4call_x7_char_ne_2_3,
   t12b_weighted_simplex_barrier,
   t12c_trotter_optimality_all_r_ge_5,
   t13a_noncomm_cook_mertz_diff,
   t13b_true_noncomm_mat_powN_quad⟩

end Catalytic.Solution
