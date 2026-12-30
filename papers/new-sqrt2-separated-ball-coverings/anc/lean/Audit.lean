import Counts
import Passes

-- All named theorems, in build order.

-- Base.lean

-- Active.lean
#print axioms P6.whole_iff
#print axioms P6.free_zero
#print axioms P6.dev_fixed
#print axioms P6.whole_of_dev
#print axioms P6.small_integer
#print axioms P6.frac_bounds
#print axioms P6.local_count
#print axioms P6.global_count
#print axioms P6.fixed_count
#print axioms P6.rank_bound

-- Vertex.lean
#print axioms P6.incidence_bound
#print axioms P6.sum_incidence
#print axioms P6.sum_rows
#print axioms P6.saturation
#print axioms P6.locked_triples
#print axioms P6.locked_half
#print axioms P6.integral_triple
#print axioms P6.triple_loss
#print axioms P6.adjacent_zero
#print axioms P6.even_direction
#print axioms P6.even_not_locked

-- Split.lean
#print axioms P6.first_hit
#print axioms P6.admits_iff
#print axioms P6.Motion.neg
#print axioms P6.zero_speed
#print axioms P6.speed_negative
#print axioms P6.slack_move
#print axioms P6.face_step
#print axioms P6.open_steps
#print axioms P6.split_locked

-- Rounding.lean
#print axioms P6.locked_round
#print axioms P6.vertex_locked
#print axioms P6.even_cycle
#print axioms P6.lemma71

-- Mean.lean
#print axioms P6.Law.const
#print axioms P6.Law.add
#print axioms P6.Law.sub
#print axioms P6.Law.mul
#print axioms P6.Law.mul_right
#print axioms P6.Law.sum
#print axioms P6.Law.mono
#print axioms P6.Law.exists_le
#print axioms P6.Law.independent
#print axioms P6.Law.left
#print axioms P6.Law.right

-- Quadratic.lean
#print axioms P6.Model.off_split
#print axioms P6.Model.diagonal_bound
#print axioms P6.Model.cross_bound
#print axioms P6.Model.dropped_bound
#print axioms P6.Model.lower_enclosure
#print axioms P6.Model.lower

-- Corner.lean
#print axioms P6.Model.mean_flat
#print axioms P6.Model.pair_affine
#print axioms P6.Model.affine_flat
#print axioms P6.lemma72

-- Endpoints.lean
#print axioms P6.weight_one
#print axioms P6.weight_mean
#print axioms P6.ends_factor
#print axioms P6.ends_mean
#print axioms P6.ends_mixed

-- Joint.lean
#print axioms P6.unit_bounds
#print axioms P6.in_cell
#print axioms P6.angle_law
#print axioms P6.slot_ne
#print axioms P6.nonangular_cell
#print axioms P6.angular_cell
#print axioms P6.cell_mean
#print axioms P6.joint_moments

-- Costs.lean
#print axioms P6.scale_pos
#print axioms P6.CellExpr.mean_le
#print axioms P6.CellExpr.midpoint
#print axioms P6.CellExpr.low_le
#print axioms P6.resolve_corner
#print axioms P6.resolve_pair
#print axioms P6.kappa_corner
#print axioms P6.kappa_bound
#print axioms P6.member_expect

-- States.lean
#print axioms P6.unit_discrete
#print axioms P6.mid_free
#print axioms P6.rounded_cell
#print axioms P6.expectation

-- Walk.lean
#print axioms P6.Whole.cast_floor
#print axioms P6.realized_arc
#print axioms P6.in_graph
#print axioms P6.walk_sum
#print axioms P6.walk_balance
#print axioms P6.proposition73

-- Constants.lean
#print axioms P6.m_pos
#print axioms P6.ball_pos
#print axioms P6.rhoB_pos
#print axioms P6.dB_pos
#print axioms P6.density_constant
#print axioms P6.mu_pos
#print axioms P6.factor_pos
#print axioms P6.c₀_eq
#print axioms P6.c₀_pos
#print axioms P6.score_identity

-- Prices.lean
#print axioms P6.Fan.no_marks
#print axioms P6.Fan.center
#print axioms P6.Fan.clip_sum
#print axioms P6.Fan.price3
#print axioms P6.Fan.price4
#print axioms P6.Fan.price6
#print axioms P6.Fan.price6_eq
#print axioms P6.Fan.price7

-- Fans.lean
#print axioms P6.Fan.angular_sum
#print axioms P6.Fan.target_five
#print axioms P6.Fan.target_balance
#print axioms P6.Fan.target_of_exhaustion
#print axioms P6.Fan.charge_nonneg
#print axioms P6.Fan.lemma47

-- Chart.lean
#print axioms P6.axis_bounds
#print axioms P6.axis_end
#print axioms P6.height_end
#print axioms P6.Run.index_loss
#print axioms P6.Run.index_total
#print axioms P6.Run.containsFan
#print axioms P6.Run.bad_walk

-- Passes.lean
#print axioms P6.survive
#print axioms P6.relax_bad
#print axioms P6.Passes.preserves
#print axioms P6.exhaustion

-- Payments.lean
#print axioms P6.lemma32_identity

-- Patch.lean
#print axioms P6.Patch.regroup
#print axioms P6.Patch.edge_payment
#print axioms P6.Patch.payment_bound
#print axioms P6.Patch.total_score
#print axioms P6.Patch.defect
#print axioms P6.Patch.full
#print axioms P6.Patch.regroup_full
#print axioms P6.Patch.theorem2ii

-- Equality.lean
#print axioms P6.Fan.labelled
#print axioms P6.Fan.degree_of_angles
#print axioms P6.Patch.no_fives
#print axioms P6.Patch.vanishing
#print axioms P6.Patch.transfer
#print axioms P6.Patch.rigid
#print axioms P6.Patch.periodic_equality

-- Packing.lean
#print axioms P6.volume_ball
#print axioms P6.volume_closed
#print axioms P6.Centres.pack
#print axioms P6.Centres.finite_bound
#print axioms P6.Centres.local_finite
#print axioms P6.Centres.mem_nearby
#print axioms P6.Centres.count_bound
#print axioms P6.Centres.neighbours
#print axioms P6.Centres.mem_shell
#print axioms P6.Centres.shell_bound

-- Boundary.lean
#print axioms P6.Patch.partial_card
#print axioms P6.BallData.complete
#print axioms P6.BallData.outer
#print axioms P6.BallData.vertex_near
#print axioms P6.BallData.volumes
#print axioms P6.BallData.solids
#print axioms P6.BallData.shell_vertex
#print axioms P6.BallData.count_partial
#print axioms P6.BallData.count_keys
#print axioms P6.boundaryFactor_pos
#print axioms P6.boundary_bound

-- Density.lean
#print axioms P6.theorem2i
#print axioms P6.Centres.upper
#print axioms P6.Centres.unshift
#print axioms P6.Centres.density_of_uniform
#print axioms P6.Centres.uniform
#print axioms P6.Centres.theorem1_density

-- Cover.lean
#print axioms P6.Centres.outside
#print axioms P6.Centres.mass_bounds
#print axioms P6.Centres.cover_upper
#print axioms P6.Centres.theorem1_balls
#print axioms P6.Patch.theorem1_periodic

-- Counts.lean
#print axioms P6.Patch.five_count
#print axioms P6.Patch.pair_count
