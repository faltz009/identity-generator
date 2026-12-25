import IdentityGenerator

/-!
Axiom audit for every headline theorem across all six layers.
Run with: `lake env lean Audit.lean`
Every theorem must depend only on Lean 4 core axioms (or no axioms at all).
-/

open IdentityGenerator.RelationalLaws
open IdentityGenerator.QuarterTurn
open IdentityGenerator.CayleyDickson
open IdentityGenerator.HopfAndSedenions
open IdentityGenerator.G2AndProjections
open IdentityGenerator.MinimalityAndClosure

-- Layer 1: Relational Laws (pure constructive logic — zero axioms!)
#print axioms disconnected_is_unobservable
#print axioms connected_world_single_web
#print axioms observer_inside_world
#print axioms static_liar_impossible_prop
#print axioms directed_liar_alternates
#print axioms directed_liar_returns
#print axioms lawvere_fixed_point
#print axioms no_complete_static_encoding
#print axioms step_up_breaks_wall
#print axioms memoryless_forgets_history
#print axioms commutative_erases_order

-- Layer 2: Quarter-Turn Generator
#print axioms J_orthogonal
#print axioms J_preserves_norm
#print axioms J_sq_neg
#print axioms J_fourth_id
#print axioms quarter_turn_forces_complex_mul
#print axioms brahmagupta_fibonacci

-- Layer 3: Cayley–Dickson Tower & Hurwitz Dichotomies
#print axioms cdConj_mul
#print axioms cd_parallelogram
#print axioms cd2_not_comm
#print axioms cd2_normSq_mul
#print axioms cd3_not_assoc
#print axioms cd3_normSq_mul
#print axioms hurwitz_cd_norm_dichotomy
#print axioms hurwitz_cd_no_zero_divisors_dichotomy

-- Layer 4: Hopf Spin, Universal 2^k-Observer Complementarity & Sedenions
#print axioms hopf_sphere_preservation
#print axioms hopf_einstein_budget
#print axioms hopf_equator_antipode
#print axioms tower_norm_conservation_all
#print axioms tower_state_recovery_all
#print axioms sedenion_2observer_conservation
#print axioms sedenion_2observer_recovery
#print axioms sedenion_blind_implies_max_partner
#print axioms pathion_2observer_fails
#print axioms sedenion_zd_iff_anti_assoc
#print axioms sedenion_zd_kernel_4d_orth_int
#print axioms sedenion_zd_isImag_and_two_sided_int

-- Layer 5: G₂ = Aut(O) & Mathematical Projections
#print axioms basic_triple_anti_assoc
#print axioms triple_zd_bijection_int
#print axioms tripleFrameMap_hom
#print axioms octonionAut_preserves_re_and_normSq_int
#print axioms g2_sedenion_zd_correspondence_int
#print axioms boolToSign_xor
#print axioms scalarToCD_mul
#print axioms clifford_cl02_relations
#print axioms spin3_double_cover
#print axioms cayley_orthogonal_embedding

-- Layer 6: Minimality, Operational Universality, 1/2 Equator & Closure
#print axioms trivial_no_distinction
#print axioms S0_cannot_separate_diag
#print axioms S0_cannot_compute_nand
#print axioms S0_cannot_compute_and
#print axioms C3_has_no_opposition
#print axioms quarterTurn_implements_and
#print axioms quarterTurn_implements_nand
#print axioms quarterTurn_universal_boolean
#print axioms sedenion_orth_partner_iff_equal_norm
#print axioms sedenion_zd_equal_norm_int
#print axioms sedenion_zd_forces_half_equator
#print axioms tower_qualitative_closure
#print axioms cd3_moufang_middle
#print axioms cd3_moufang_left
#print axioms cd3_moufang_right
#print axioms bott_periodicity_dim
#print axioms G2Stab_uv_action
#print axioms G2Stab_uvp_is_identity
#print axioms pythagorean_orthogonal_sum
#print axioms quadratic_scale_invariance_half_law
#print axioms rope_relative_phase_invariance
