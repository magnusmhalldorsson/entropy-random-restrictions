import EntropyBridge
import Connectivity
import LocalComparison
import Mixing
import Deletion
import Mutual
import GibbsEdge
import PairProjection
import Separation
import ChoiceLaw
import CoverLaw
import CoverMixing
import CoverWarm
import FiniteBound
import UnitProjection
import Terminal
import Abstain
import ChoiceDeletion
import Symbol
import Reveal
import PinAverage
import Global
import Pinned
import Rows
import Partition
import Bridge
import SmallBlock
import SmallTests
import Criterion
import Observation
import History
import DropChain
import SpectralInverse
import Groups
import CellCost
import ColumnCost
import Proposition
import Amplification
import AmpUnit
import Master
import Independent
import UniformColumns
import CliqueBounds
import PinnedClique
import PrefixTransfer
import PrefixOrder
import PrefixScalar
import CliqueCaps
import BernoulliClique
import PrefixEI
import LiveGraph
import LivePin
import LiveProof
import GrowingTerminal
import CliqueLaw
import CliqueTilt
import CliqueEstimates
import CliqueResponse
import CliqueMix
import CliqueSeparation
import LiveProjection
import FullSupport
import LiveAverage
import LiveRule
import LiveNonempty
import TerminalSize
import SharperClique
import LiveEntropy
import MutualComparison
import LiveEquiv
import LiveFunctional
import MutualPreferences

/-!
# Dependency audit

Run `lake env lean GeneralFramework.lean` after building.
See VERIFICATION.md for exact hypotheses and scope.
-/

#print axioms EntropyBridge.keep_one
#print axioms EntropyBridge.keep_mono
#print axioms EntropyBridge.keep_mul
#print axioms EntropyBridge.keep_hasDerivAt
#print axioms EntropyBridge.retain
#print axioms EntropyBridge.weighted_cost
#print axioms EntropyBridge.absorb
#print axioms EntropyBridge.marginal_sum
#print axioms EntropyBridge.marginal_comp
#print axioms EntropyBridge.marginal_test
#print axioms EntropyBridge.Supported.map
#print axioms EntropyBridge.Supported.refresh_left
#print axioms EntropyBridge.Supported.refresh_right
#print axioms EntropyBridge.marginal_refresh
#print axioms EntropyBridge.kl_self
#print axioms EntropyBridge.kl_nonneg
#print axioms EntropyBridge.kl_chain
#print axioms EntropyBridge.kl_refresh
#print axioms EntropyBridge.kl_marginal_le
#print axioms EntropyBridge.lifted_cost_le
#print axioms EntropyBridge.kl_conditional
#print axioms EntropyBridge.marginal_given
#print axioms EntropyBridge.kl_refine
#print axioms EntropyBridge.kl_same_fibres
#print axioms EntropyBridge.residual_drop
#print axioms EntropyBridge.pinned_drops
#print axioms EntropyBridge.residual_full
#print axioms EntropyBridge.retain_kl
#print axioms EntropyBridge.given_sum
#print axioms EntropyBridge.Supported.given
#print axioms EntropyBridge.lifted_regular_zero
#print axioms EntropyBridge.retain_uniform
#print axioms EntropyBridge.move_symm
#print axioms EntropyBridge.component_competitor
#print axioms EntropyBridge.component_refresh
#print axioms EntropyBridge.connected_of_pins
#print axioms EntropyBridge.all_pins_connected
#print axioms LocalComparison.remainder
#print axioms LocalComparison.dual
#print axioms LocalComparison.sqrt_rescale
#print axioms LocalComparison.hell_le
#print axioms LocalComparison.scalar
#print axioms LocalComparison.distance
#print axioms LocalComparison.transfer
#print axioms LocalComparison.two_steps
#print axioms LocalComparison.solve
#print axioms LocalComparison.output_row
#print axioms LocalComparison.summed_columns
#print axioms Mixing.average_const
#print axioms Mixing.average_mass
#print axioms Mixing.project_exposed
#print axioms Mixing.exposed_support
#print axioms Mixing.average_support
#print axioms Mixing.kl_average
#print axioms Mixing.scan_support
#print axioms Mixing.scan_mass
#print axioms Mixing.scan_stationary
#print axioms Mixing.scan_drop
#print axioms Mixing.scan_contraction
#print axioms Mixing.run_law
#print axioms Mixing.kl_decay
#print axioms Mixing.tv_sq_le_kl
#print axioms Mixing.tv_decay
#print axioms Mixing.mixing
#print axioms Mixing.point_kl
#print axioms Mixing.worst_start
#print axioms Mixing.polynomial_alphabet
#print axioms Deletion.edge_budget
#print axioms Deletion.slope_nonpos
#print axioms Deletion.logPhi_support
#print axioms Deletion.logPhi_antitone
#print axioms Deletion.target_support
#print axioms Deletion.log_gain
#print axioms Deletion.gain_from_budget
#print axioms Deletion.logPhi_drop
#print axioms Deletion.target_deletion
#print axioms Deletion.target_split
#print axioms Deletion.Tree.toCertificate
#print axioms Deletion.certificate_lower
#print axioms Deletion.logPhi_terminal
#print axioms Deletion.logPhi_power
#print axioms Deletion.target_power
#print axioms Deletion.average_lower
#print axioms Deletion.coefficient_lower
#print axioms Mutual.reward_properties
#print axioms Mutual.cubic_cutoff
#print axioms Mutual.marginal_bound
#print axioms Mutual.incoming_bound
#print axioms Mutual.pairProb_bounds
#print axioms Mutual.removed_bounds
#print axioms Mutual.restored_bound
#print axioms Mutual.conditional_kl
#print axioms Mutual.event_projection
#print axioms Mutual.log_one_sub_bounds
#print axioms Mutual.marginal_cost
#print axioms Mutual.event_cost
#print axioms Mutual.exponent_bound
#print axioms Mutual.reciprocal_edge
#print axioms Mutual.exponent_precision
#print axioms Mutual.exponent_range
#print axioms Mutual.edge_cap
#print axioms Mutual.uniform_cap
#print axioms Mutual.exponent_transfer
#print axioms Mutual.fifth_power
#print axioms Mutual.sextic_identity
#print axioms Mutual.three_label_contraction
#print axioms GibbsEdge.Law.X_nonneg
#print axioms GibbsEdge.Law.incoming_nonneg
#print axioms GibbsEdge.Law.p_nonneg
#print axioms GibbsEdge.Law.mixed_nonneg
#print axioms GibbsEdge.Law.denom_pos
#print axioms GibbsEdge.Law.local_upper
#print axioms GibbsEdge.Law.p_upper
#print axioms GibbsEdge.Law.p_bound
#print axioms GibbsEdge.Law.incoming_bound
#print axioms GibbsEdge.Law.mixed_upper
#print axioms GibbsEdge.Law.mixed_bound
#print axioms GibbsEdge.Law.mixed_incoming
#print axioms GibbsEdge.Law.inverse_lower
#print axioms GibbsEdge.Law.local_lower
#print axioms GibbsEdge.Law.p_lower
#print axioms GibbsEdge.Law.reciprocal_local
#print axioms GibbsEdge.Law.reciprocal_lower
#print axioms GibbsEdge.edge_bounds
#print axioms PairProjection.conditional_sum
#print axioms PairProjection.conditional_supported
#print axioms PairProjection.conditional_cost
#print axioms PairProjection.forced
#print axioms PairProjection.pair_projection
#print axioms PairProjection.gibbs_cap
#print axioms PairProjection.gibbs_lower
#print axioms Separation.mutual_lower
#print axioms Separation.greedy_size
#print axioms Separation.mutual_graph_lower
#print axioms Separation.tangent
#print axioms Separation.G_lower
#print axioms Separation.pair_lower
#print axioms Separation.symmetrised
#print axioms Separation.label_cap
#print axioms Separation.label_lower
#print axioms ChoiceLaw.Model.X_edge
#print axioms ChoiceLaw.Model.X_binary
#print axioms ChoiceLaw.Model.X_update
#print axioms ChoiceLaw.Model.row_at
#print axioms ChoiceLaw.Model.row_binary
#print axioms ChoiceLaw.Model.count_update
#print axioms ChoiceLaw.Model.weight_update
#print axioms ChoiceLaw.Model.row_sum
#print axioms ChoiceLaw.Model.incoming_update
#print axioms ChoiceLaw.Model.weight_sum
#print axioms ChoiceLaw.Model.forced_sum
#print axioms ChoiceLaw.Model.swap_sum
#print axioms ChoiceLaw.Model.weighted_identity
#print axioms ChoiceLaw.Model.Z_pos
#print axioms ChoiceLaw.Model.identity
#print axioms CoverMixing.follow_append_site
#print axioms CoverMixing.refresh_average
#print axioms CoverMixing.scan_average
#print axioms CoverMixing.run_average
#print axioms CoverMixing.run_first
#print axioms CoverMixing.tv_average
#print axioms CoverMixing.tv_unit
#print axioms CoverMixing.density_kl
#print axioms CoverMixing.missed_sum
#print axioms CoverMixing.missed_one
#print axioms CoverMixing.burn_prefix
#print axioms CoverMixing.cover_bound
#print axioms CoverMixing.coupon
#print axioms CoverMixing.cover_mixing
#print axioms CoverWarm.fibre
#print axioms CoverWarm.pattern_constant
#print axioms CoverWarm.fibre_pattern
#print axioms CoverWarm.preserve
#print axioms CoverWarm.insert_bound
#print axioms CoverWarm.schedule_append
#print axioms CoverWarm.schedule_support
#print axioms CoverWarm.mass_nonneg
#print axioms CoverWarm.visited
#print axioms CoverWarm.full
#print axioms CoverWarm.covering
#print axioms CoverWarm.mixing
#print axioms EntropyBridge.local_nonneg
#print axioms EntropyBridge.density_deviation
#print axioms EntropyBridge.edge_deviation
#print axioms EntropyBridge.path_deviation
#print axioms EntropyBridge.kl_pairwise_bound
#print axioms EntropyBridge.finite_bound
#print axioms EntropyBridge.finite_pinned_bound
#print axioms UnitProjection.unit
#print axioms Terminal.coefficient_unit
#print axioms Abstain.exterior_mass
#print axioms Abstain.local_cost
#print axioms ChoiceDeletion.equal_cost
#print axioms ChoiceDeletion.reduce
#print axioms ChoiceDeletion.lower
#print axioms ChoiceDeletion.ratio
#print axioms ChoiceDeletion.some_large
#print axioms Symbol.log_sum
#print axioms Symbol.data_processing
#print axioms Symbol.refresh_data_processing
#print axioms Reveal.fibre_average
#print axioms Reveal.tower
#print axioms Reveal.regroup
#print axioms Reveal.increment
#print axioms Reveal.telescope
#print axioms Reveal.symbol_bound
#print axioms Global.residual_nonneg
#print axioms Global.residual_le
#print axioms Global.project_outside
#print axioms Global.average_residual
#print axioms Global.cost_nonneg
#print axioms Global.lift_norm
#print axioms Global.lift_idem
#print axioms Global.lift_residual
#print axioms Global.lift_regular
#print axioms Global.lift_exceptional
#print axioms Global.lift_cost
#print axioms Global.conditional_AT
#print axioms Global.one_subset
#print axioms Global.budget_sum
#print axioms Global.comparison
#print axioms Global.full_weight
#print axioms Global.absorb_full
#print axioms Global.tensorisation
#print axioms Global.pin_root
#print axioms Global.pin_norm
#print axioms Global.pin_nonneg
#print axioms Global.pin_fixed
#print axioms Global.refine_given
#print axioms Global.pin_closed
#print axioms Global.pinned_tensorisation
#print axioms Global.average_row
#print axioms Global.average_regular
#print axioms Global.average_exceptional
#print axioms Global.bad_nonneg
#print axioms Global.bad_diagonal
#print axioms Global.row_tensorisation
#print axioms Partition.Valid.subset
#print axioms Partition.Valid.index
#print axioms Partition.Valid.sum
#print axioms Partition.same_refresh
#print axioms Partition.outside_iff
#print axioms Partition.obs_iff
#print axioms Partition.injective
#print axioms Partition.residual_eq
#print axioms Partition.single
#print axioms Partition.full
#print axioms Partition.erase
#print axioms Partition.drop
#print axioms Partition.transfer
#print axioms Partition.fixed_given
#print axioms Global.bridge_regular
#print axioms Global.singleton_drop
#print axioms Global.bridge_exceptional
#print axioms SmallBlock.tv_le
#print axioms SmallBlock.affinity_kl
#print axioms SmallBlock.zero_fibre
#print axioms SmallBlock.gain_test
#print axioms SmallBlock.gain_expect
#print axioms SmallBlock.gain_square
#print axioms SmallBlock.gain_remaining
#print axioms SmallBlock.pair_remaining
#print axioms SmallBlock.cost_nonneg
#print axioms SmallBlock.average_site
#print axioms SmallBlock.average_costs
#print axioms SmallBlock.average_bound
#print axioms SmallBlock.marginal_full
#print axioms SmallBlock.singleton
#print axioms SmallBlock.variance
#print axioms SmallBlock.refresh_average
#print axioms SmallBlock.bounded_test
#print axioms SmallBlock.marginal_deviation
#print axioms SmallBlock.intermediate
#print axioms SmallBlock.marginal_bound
#print axioms SmallBlock.entropy_count
#print axioms SmallBlock.small_block
#print axioms SmallTests.centred_cov
#print axioms SmallTests.centred_var
#print axioms SmallTests.var_nonneg
#print axioms SmallTests.pair
#print axioms SmallTests.pin_more
#print axioms SmallTests.Test.good
#print axioms SmallTests.Test.bound
#print axioms SmallTests.Block.bound
#print axioms Criterion.tested_columns
#print axioms Criterion.regular_row
#print axioms Criterion.exceptional_row
#print axioms Criterion.exceptional_charges
#print axioms Criterion.tensorisation
#print axioms Block.coarser
#print axioms Block.same_given
#print axioms Block.below
#print axioms Block.given_positive
#print axioms Block.nested
#print axioms Block.predict_symbol
#print axioms Block.average
#print axioms Block.refine_mass
#print axioms Block.refresh_prediction
#print axioms Block.agree
#print axioms Block.refine_obs
#print axioms Block.after_obs
#print axioms Block.weighted_const
#print axioms Block.refresh_prob
#print axioms Block.p_support
#print axioms Block.increment_pin
#print axioms Block.on_fibre
#print axioms Block.symbol_response
#print axioms Block.empty_residual
#print axioms Block.drop_chain
#print axioms Block.Order.remaining_subset
#print axioms Block.Order.remaining_present
#print axioms Block.Order.remaining_target
#print axioms Block.Order.remaining_path
#print axioms SpectralInverse.summable_powers
#print axioms SpectralInverse.real_product
#print axioms SpectralInverse.power_nonneg
#print axioms SpectralInverse.series_nonneg
#print axioms SpectralInverse.series_eq
#print axioms SpectralInverse.eq_inverse
#print axioms SpectralInverse.exists_inverse
#print axioms Block.worst_bound
#print axioms Block.worst_nonneg
#print axioms Block.one_cell
#print axioms Block.column_step
#print axioms Block.group_response
#print axioms Block.group_sum
#print axioms Block.Tests.T_nonneg
#print axioms Block.Tests.U_nonneg
#print axioms Block.Tests.active_response
#print axioms Block.Tests.full_response
#print axioms Block.expense_nonneg
#print axioms Block.expense_sum
#print axioms Block.retained_marginal
#print axioms Block.expense_bound
#print axioms Block.gap_step
#print axioms Block.updated_amp
#print axioms Block.scalar_symbol
#print axioms Block.cost_drop
#print axioms Block.scalar_step
#print axioms Block.cellCost_nonneg
#print axioms Block.cellCost_sum_le
#print axioms Block.column_cost
#print axioms Block.Tests.recurrence
#print axioms Block.Tests.drop_bound
#print axioms Block.Tests.joint
#print axioms Block.Tests.single
#print axioms Global.Amplify.mono
#print axioms Global.agreement
#print axioms Global.mass_eq
#print axioms Global.pattern_pin
#print axioms Global.insert_marginal
#print axioms Global.insert_joint
#print axioms Global.normalize_marginal
#print axioms Global.amplify_cover
#print axioms Global.outside_exterior
#print axioms Global.split_time
#print axioms Global.mixing_time
#print axioms Global.Amplify.one_le
#print axioms Master.sound
#print axioms Master.theorem_one
#print axioms Master.mixing_time
#print axioms Independent.keep_const
#print axioms Independent.keep_sum
#print axioms Independent.expectation
#print axioms Independent.weight_sum
#print axioms Independent.weight_nonneg
#print axioms Independent.support
#print axioms Independent.pinned_drops
#print axioms Independent.retention
#print axioms Independent.tensorisation
#print axioms Block.col_mass
#print axioms Block.Tests.worst_sum
#print axioms Block.Tests.uniform_AT
#print axioms CliqueBounds.L_nonneg
#print axioms CliqueBounds.row_sum
#print axioms CliqueBounds.col_sum
#print axioms CliqueBounds.empty_rest
#print axioms CliqueBounds.col_at
#print axioms CliqueBounds.Bounds.pos
#print axioms CliqueBounds.Bounds.size_pos
#print axioms CliqueBounds.Bounds.amp
#print axioms CliqueBounds.Bounds.change_at
#print axioms CliqueBounds.Bounds.input
#print axioms CliqueBounds.Bounds.row
#print axioms CliqueBounds.Bounds.scale
#print axioms CliqueBounds.Bounds.small_T
#print axioms CliqueBounds.Bounds.small_U
#print axioms CliqueBounds.Bounds.large_enough
#print axioms CliqueBounds.Bounds.constant
#print axioms CliqueBounds.Bounds.at_bound
#print axioms CliqueBounds.upper
#print axioms CliqueBounds.Bounds.intersect_eq
#print axioms CliqueBounds.Bounds.pin_support
#print axioms CliqueBounds.Bounds.prob_inter
#print axioms CliqueBounds.Bounds.frozen
#print axioms CliqueBounds.Bounds.witness
#print axioms CliqueBounds.Bounds.prefix_obs
#print axioms CliqueBounds.Bounds.if_pinned
#print axioms CliqueBounds.Bounds.after_inter
#print axioms CliqueBounds.Bounds.diff_bound
#print axioms CliqueBounds.Bounds.pin_input
#print axioms CliqueBounds.Bounds.pin_row
#print axioms CliqueBounds.Bounds.pin_cost
#print axioms CliqueBounds.Bounds.pinned
#print axioms Prefix.full_given
#print axioms Prefix.full_prob
#print axioms Prefix.marginal_floor
#print axioms Prefix.ampl
#print axioms Prefix.prefix_row
#print axioms Prefix.truncated
#print axioms Prefix.u_nonneg
#print axioms Prefix.u_step
#print axioms Prefix.u_sum
#print axioms Prefix.Order.schedule
#print axioms Prefix.Order.exists_order
#print axioms Prefix.gap_le_cost
#print axioms Prefix.cost_scale
#print axioms Prefix.self_q
#print axioms Prefix.marginal_scalar
#print axioms SpectralInverse.stable_of_rows
#print axioms SpectralInverse.series_col_bound
#print axioms Block.Tests.caps_of_columns
#print axioms CliqueBounds.Bounds.small_row
#print axioms CliqueBounds.Bounds.stable
#print axioms CliqueBounds.Bounds.caps
#print axioms CliqueBounds.Bounds.pinned_caps
#print axioms CliqueBounds.Bounds.regular
#print axioms CliqueBounds.Bounds.bernoulli
#print axioms Prefix.response
#print axioms Prefix.marginal
#print axioms Prefix.uniform
#print axioms Live.max_set
#print axioms Live.rank_bound
#print axioms Live.rank_pos
#print axioms Live.rank_le
#print axioms Live.lift_set
#print axioms Live.rank_induce
#print axioms Live.Parts.sizes
#print axioms Live.Parts.ranks
#print axioms Live.density
#print axioms Live.abstain_sub
#print axioms Live.extend_agree
#print axioms Live.count_pin
#print axioms Live.prob_pin
#print axioms Live.extend_restrict
#print axioms Live.point_pin
#print axioms Live.loss_equal
#print axioms Live.point_marg
#print axioms Live.Cost.at_abstention
#print axioms Live.card_rest
#print axioms Live.reduce
#print axioms Live.lower
#print axioms Live.some_large
#print axioms Live.terminal_scale
#print axioms Live.adjusted_average
#print axioms Live.growing
#print axioms Clique.law_pos
#print axioms Clique.law_sum
#print axioms Clique.mass_pos
#print axioms Clique.clear
#print axioms Clique.pin_iff
#print axioms Clique.after_eq
#print axioms Clique.prob_mass
#print axioms Clique.prob_pos
#print axioms Clique.row_self
#print axioms Clique.law_ratio
#print axioms Clique.incoming_mass
#print axioms Clique.mass_choice
#print axioms Clique.choice
#print axioms Clique.pair
#print axioms Clique.tilt_ratio
#print axioms Clique.bonus_pos
#print axioms Clique.inactive
#print axioms Clique.active_ratio
#print axioms Clique.tilt
#print axioms Clique.total_prob
#print axioms Clique.tower_prob
#print axioms Clique.incoming_bounds
#print axioms Clique.Identities.compare_self
#print axioms Clique.Identities.self_bounds
#print axioms Clique.Identities.bounds
#print axioms Clique.Identities.small_incoming
#print axioms Clique.Identities.free_bound
#print axioms Clique.Identities.multiplier
#print axioms Clique.Identities.from_change
#print axioms Clique.Identities.change_bound
#print axioms Clique.Identities.change
#print axioms Block.Tests.amplify
#print axioms CliqueBounds.Bounds.mixing_time
#print axioms Clique.identities
#print axioms Clique.parameters
#print axioms Clique.tests
#print axioms Clique.entropy
#print axioms Clique.rank_one
#print axioms Clique.no_bonus
#print axioms Clique.deletion
#print axioms Clique.separation
#print axioms Clique.mixing
#print axioms Live.sum_pairs
#print axioms Live.projection_sum
#print axioms Live.projection_weights
#print axioms Live.product_path
#print axioms Live.exterior_loss
#print axioms Live.initial_bound
#print axioms Live.extend_at
#print axioms Live.put_back
#print axioms Live.restrict_extend
#print axioms Live.rest_mass
#print axioms Live.rest_given
#print axioms Live.site_nonneg
#print axioms Live.full_chain
#print axioms Live.child_kl
#print axioms Live.average_site
#print axioms Live.cost_of_columns
#print axioms Live.Rule.toProof
#print axioms Live.pin_valid
#print axioms Live.assemble
#print axioms Live.build
#print axioms Live.rule_exists
#print axioms Clique.entropy_pinned
#print axioms Clique.exists_certificate
#print axioms Clique.growing_average
#print axioms Clique.growing_bound
#print axioms Clique.terminal_size
#print axioms CliqueBounds.Bounds.parameter_bound
#print axioms CliqueBounds.Bounds.quarter_constant
#print axioms CliqueBounds.Bounds.quarter
#print axioms Clique.quarter_pinned
#print axioms Clique.quarter_entropy
#print axioms Live.density_mul
#print axioms Live.ent_ratio
#print axioms Live.cond_density
#print axioms Live.ent_cond
#print axioms Live.EI.projection
#print axioms Live.entropy_drop
#print axioms Live.WeightedAT.terminal
#print axioms Live.Rule.terminalEntropy
#print axioms Live.Rule.stepEntropy
#print axioms Clique.uniform_pinned
#print axioms Clique.comparison
#print axioms Clique.worst_start
#print axioms Live.phi_mul
#print axioms Live.scale_ent
#print axioms Live.scale_cond
#print axioms Live.cond_total
#print axioms Live.normalize_test
#print axioms Live.ei_iff
#print axioms Live.weighted_iff
#print axioms Live.weighted_of_global
#print axioms Live.Functional.toRule
#print axioms Live.functional_iff
#print axioms Live.functional_exists
#print axioms Live.Functional.lower
#print axioms Clique.entropic_independence
#print axioms Clique.retention
#print axioms Clique.random_restrictions
#print axioms Clique.functional_separation
