/-
  AuditAxioms.lean
  Independent axiom audit for all 37 substantive theorems in RateInheritanceDavies.
  Confirms every endpoint uses strictly standard Lean axioms within
  [propext, Classical.choice, Quot.sound] with 0 sorry, 0 native_decide.
-/
import RateInheritanceDavies

open RateInheritanceDavies

-- Part 1: Core rational inequalities & discrete pigeonhole (4)
#print axioms RatQ.am_gm_two
#print axioms RatQ.abs_two_mul_le_sum_sq
#print axioms finSum_le_finSum
#print axioms finSum_exists_le_avg

-- Part 2: KMS inner product & strict-secular Davies exactness (10)
#print axioms kmsInner_symm
#print axioms kmsNormSq_nonneg
#print axioms diag_offdiag_kms_pythagoras
#print axioms weightedDirichlet_nonneg
#print axioms identity_in_dirichlet_kernel
#print axioms kernel_shift_dirichlet_invariant
#print axioms strict_secular_2level_gibbs_stationary
#print axioms strict_secular_2level_kms_symmetric
#print axioms strict_secular_2level_weighted_commutator
#print axioms strict_secular_2level_diag_offdiag_additive

-- Part 3: Finite-Δω coarse-graining defect theorems (3)
#print axioms coarse_grain_3level_breaks_gibbs
#print axioms coarse_grain_3level_breaks_kms_symmetry
#print axioms coarse_grain_3level_breaks_pinching_comm

-- Part 4: Variational monotonicity, global-kernel projection & v1 Table 1 refutation (6)
#print axioms variational_ceiling_monotonicity
#print axioms variational_floor_monotonicity_global_kernel
#print axioms centered_rayleigh_ge_raw_rayleigh
#print axioms subspace_kernel_nonmonotonicity_witness
#print axioms uncentered_deflation_below_gap_witness
#print axioms v1_table1_monotonicity_contradiction

-- Part 5: Exact Bogoliubov 1/N dilution, ℓ₁ sum rule, parity & delocalization (8)
#print axioms bogoliubov_sx_sum_rule
#print axioms bogoliubov_sx_min_rate_le_inv_N
#print axioms bogoliubov_pair_avg_le_max
#print axioms bogoliubov_quadratic_rayleigh_le_max_mode
#print axioms sz_omega0_l1_sum_rule
#print axioms sz_omega0_min_dephasing_le_inv_N_sq
#print axioms parity_commutes_gives_kernel
#print axioms pythagorean_delocalization_unit_interval

-- Part 6: Refutation of v1 Prop. 8.4, KMS–BKM bridge & operational resource horizon (6)
#print axioms counterexample_v1_prop84_offdiag_drop
#print axioms bkm_kms_single_sector_exact_cancellation
#print axioms bkm_kms_multisector_two_sided_sandwich
#print axioms linearized_power_floor_from_coherent_gap
#print axioms pinching_mlsi_resource_horizon_nogo
#print axioms dilution_recedes_horizon_power
#print axioms standing_wave_boundary_amplitude_le_two_inv_N
#print axioms odd_parity_spectator_eigenvalues
