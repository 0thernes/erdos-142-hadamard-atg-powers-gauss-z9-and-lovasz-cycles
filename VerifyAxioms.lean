/-
Copyright (c) 2026 Alexander Stephen Donahue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Wave7Crowns

/-!
# VerifyAxioms

Complete kernel axiom audit for the Wave-7 Sovereign Suite (`Wave7Crowns`).
Every exported headline theorem across the Core kernel, Pillars 1–5, and
Non-Vacuity / Adversarial Controls must depend strictly on a subset of the
standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`, with ZERO
`sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms.
-/

-- Core (QRat, AM-GM, QS5)
#print axioms Wave7Crowns.QRat.bernoulli
#print axioms Wave7Crowns.am_gm_qrat
#print axioms Wave7Crowns.QS5.heron5_bounds
#print axioms Wave7Crowns.QS5.nonneg_mul
#print axioms Wave7Crowns.QS5.nonneg_ofQRat_mp

-- Pillar 1: Hadamard, Frobenius–AM-GM, Tao Diagonal Slice Rank, CW Separation & Z[√2] Transfer
#print axioms Wave7Crowns.HadamardATG.detQ_mul
#print axioms Wave7Crowns.HadamardATG.detQ_transpose
#print axioms Wave7Crowns.HadamardATG.hadamard_det_sq_le_prod_row_norms
#print axioms Wave7Crowns.HadamardATG.hadamard_frob_amgm_all_s
#print axioms Wave7Crowns.HadamardATG.tao_slice_rank_diag_exact
#print axioms Wave7Crowns.HadamardATG.cwTensor3_all_three_cuts_full_rank
#print axioms Wave7Crowns.HadamardATG.ZSqrt2.quad_trace_two_error_split

-- Pillar 2: Effective All-t Wigert–Ramanujan, All-d Powers Additive Energy & Rudin Bridge
#print axioms Wave7Crowns.AllPowersEnergy.wigert_ramanujan_all_t
#print axioms Wave7Crowns.AllPowersEnergy.power_diff_rep_le_tau
#print axioms Wave7Crowns.AllPowersEnergy.all_powers_energy_near_quadratic
#print axioms Wave7Crowns.AllPowersEnergy.sumset_mul_energy_ge_pow4
#print axioms Wave7Crowns.AllPowersEnergy.congruum_three_squares_ap
#print axioms Wave7Crowns.AllPowersEnergy.squares_in_ap_Q5_ge_4
#print axioms Wave7Crowns.AllPowersEnergy.squares_in_ap_Q8_ge_5
#print axioms Wave7Crowns.AllPowersEnergy.rudin_energy_to_count_bridge

-- Pillar 3: Cyclotomic Gauss-Sum Analytic Rank, Cubic Hessian, Rényi-2 & M03 Reduction
#print axioms Wave7Crowns.GaussBiasRank.cycIntVal_sq_le_galoisEnergy
#print axioms Wave7Crowns.GaussBiasRank.linear_expSum_const
#print axioms Wave7Crowns.GaussBiasRank.gauss_sum_sq_eq_card_kernel
#print axioms Wave7Crowns.GaussBiasRank.cubic_hessian_bias_kernel_bound
#print axioms Wave7Crowns.GaussBiasRank.renyi2_subspace_conditioning
#print axioms Wave7Crowns.GaussBiasRank.linear_vs_quadratic_codim_collapse
#print axioms Wave7Crowns.GaussBiasRank.linear_vs_quadratic_codim_unbounded
#print axioms Wave7Crowns.GaussBiasRank.m03_quadratic_spreadness_4ap_reduction_ONLY

-- Pillar 4: All-Prime Carry Polynomial, Petrov–Pohoata (ℤ/p²ℤ)^n Slice Rank, Chernoff & 1D Extremals
#print axioms Wave7Crowns.AllPrimeP2SliceRank.all_prime_carry_poly_identity
#print axioms Wave7Crowns.AllPrimeP2SliceRank.carry3_explicit_formula
#print axioms Wave7Crowns.AllPrimeP2SliceRank.fp_kernel_large_support
#print axioms Wave7Crowns.AllPrimeP2SliceRank.fp_diag_le_slice_rank
#print axioms Wave7Crowns.AllPrimeP2SliceRank.ind1_hasWeightedDeg
#print axioms Wave7Crowns.AllPrimeP2SliceRank.petrov_pohoata_all_prime_p2_slice_rank
#print axioms Wave7Crowns.AllPrimeP2SliceRank.weighted_count_chernoff_qrat
#print axioms Wave7Crowns.AllPrimeP2SliceRank.r3_z9_all_n_explicit
#print axioms Wave7Crowns.AllPrimeP2SliceRank.r3_z25_all_n_explicit
#print axioms Wave7Crowns.AllPrimeP2SliceRank.r3_z49_all_n_explicit
#print axioms Wave7Crowns.AllPrimeP2SliceRank.r3_coset_lifting_all_mt
#print axioms Wave7Crowns.AllPrimeP2SliceRank.r3_z9t_all_n_explicit
#print axioms Wave7Crowns.AllPrimeP2SliceRank.r3_z9_1d_exact
#print axioms Wave7Crowns.AllPrimeP2SliceRank.r3_z8_1d_exact
#print axioms Wave7Crowns.AllPrimeP2SliceRank.r4_z8_1d_exact
#print axioms Wave7Crowns.AllPrimeP2SliceRank.r4_z9_1d_exact

-- Pillar 5: Lovász Kronecker-Telescoping Engine, Exact Θ(C₅) = √5, Balanced Binary & C₇..C₁₅ Sandwiches
#print axioms Wave7Crowns.strongProd_indep_pow
#print axioms Wave7Crowns.lovasz_upper_all_d_qrat
#print axioms Wave7Crowns.regular_sos_to_lovasz_qrat
#print axioms Wave7Crowns.lovasz_upper_all_d_qs5
#print axioms Wave7Crowns.lovasz_c5_upper_all_d
#print axioms Wave7Crowns.balanced_binary_cn_D_lower
#print axioms Wave7Crowns.c5_lower_all_even
#print axioms Wave7Crowns.lovasz_c5_shannon_capacity_exact
#print axioms Wave7Crowns.c9_3_lower_81
#print axioms Wave7Crowns.c17_4_lower_4913
#print axioms Wave7Crowns.cyclic_cholesky_exact
#print axioms Wave7Crowns.lovasz_odd_cycle_all_d_upper
#print axioms Wave7Crowns.lovasz_c7_upper_all_d
#print axioms Wave7Crowns.lovasz_c9_upper_all_d
#print axioms Wave7Crowns.lovasz_c11_upper_all_d
#print axioms Wave7Crowns.lovasz_c13_upper_all_d
#print axioms Wave7Crowns.lovasz_c15_upper_all_d
#print axioms Wave7Crowns.c7_5_lower_343
#print axioms Wave7Crowns.c7_4_lower_105
#print axioms Wave7Crowns.c11_3_lower_148
#print axioms Wave7Crowns.c13_3_lower_247
#print axioms Wave7Crowns.c15_3_lower_381
#print axioms Wave7Crowns.low_odd_cycles_complete_sandwich_C5_to_C15

-- Non-Vacuity Witnesses & Sharp Adversarial Negative Controls (All 5 Pillars)
#print axioms Wave7Crowns.Controls.control_p1_hadamard_equality_orthogonal
#print axioms Wave7Crowns.Controls.control_p1_hadamard_strict_nonorthogonal
#print axioms Wave7Crowns.Controls.control_p1_cw_separation_d4
#print axioms Wave7Crowns.Controls.control_p2_wigert_nontrivial_t2
#print axioms Wave7Crowns.Controls.control_p2_congruum_nonvacuous
#print axioms Wave7Crowns.Controls.control_p2_negative_non_power_high_energy
#print axioms Wave7Crowns.Controls.control_p3_gauss_sum_nondegenerate_f3
#print axioms Wave7Crowns.Controls.control_p3_gauss_sum_degenerate_f3
#print axioms Wave7Crowns.Controls.control_p3_m03_reduction_nonvacuous_and_necessary
#print axioms Wave7Crowns.Controls.control_p4_p2_strictly_beats_eg_coset_union
#print axioms Wave7Crowns.Controls.control_p4_1d_adversarial_sharpness
#print axioms Wave7Crowns.Controls.control_p5_c5_1d_exact_2
#print axioms Wave7Crowns.Controls.control_p5_low_odd_cycles_strict_sandwiches
