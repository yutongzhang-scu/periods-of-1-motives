import Periods
import Lean.Util.CollectAxioms

/-! # Audit every declaration in every imported project module

Fail if a project declaration transitively uses a nonstandard axiom.
This test also covers private names and generated auxiliary declarations.
It does not validate the mathematical interpretation of the hypotheses.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Periods).isPrefixOf mod then
      modules := modules + 1
      for name in data.constNames do
        count := count + 1
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "Nonstandard axiom {ax} required by {name} in {mod}"
          used := used.insert ax
  if count == 0 then
    throwError "No project declarations found"
  logInfo m!"Checked {count} declarations in {modules} modules. Axioms used {used.toArray}"

#print axioms Periods.MatrixLocus.bounded_dense_product
#print axioms Periods.GenericLift.of_relations
#print axioms Periods.HodgeWords.infinitesimal
#print axioms Periods.HodgeWords.fixed_rational
#print axioms Periods.HodgeWords.rational_lie
#print axioms Periods.HodgeWords.bounded
#print axioms Periods.Transport.PolynomialSpace.class_bound
#print axioms Periods.Transport.Point.contained
#print axioms Periods.HodgeWords.defining
#print axioms Periods.Transport.IsMarked.integrate
#print axioms Periods.Packet.RankMinor.complete
#print axioms Periods.Packet.Frame.system
#print axioms Periods.Packet.System.pivot
#print axioms Periods.Sheet.Bits.numerator
#print axioms Periods.Sheet.Subpower.costAt
#print axioms Periods.Packet.SystemTest.pivot
#print axioms Periods.Fixed.locus_eq
#print axioms Periods.Fixed.equality
#print axioms Periods.Fixed.toric_bound
#print axioms Periods.Path.Relative.comparison
#print axioms Periods.Path.endpoint_independent
#print axioms Periods.Path.transition_endpoint
#print axioms Periods.Transport.Jets.LocalChart.pullback
#print axioms Periods.Transport.Jets.Equations.uniform
#print axioms Periods.Transport.Jets.Restricted.truncations
#print axioms Periods.Transport.Jets.injective
#print axioms Periods.Sheet.SequenceGap.uniform
#print axioms Periods.Sheet.Rapid.compare
#print axioms Periods.Packet.PolynomialPivot.eval_numerator
#print axioms Periods.Packet.CentralInput.data
#print axioms Periods.Transport.presented_motivic_bound
#print axioms Periods.Transport.presented_allone
#print axioms Periods.Transport.presented_fixed
#print axioms Periods.Transport.Spread.summand
#print axioms Periods.Transport.Spread.inclusion
#print axioms Periods.Transport.ComparisonChart.tangent
#print axioms Periods.FlatConnection.equation
#print axioms Periods.Transport.Family.period_inequality
#print axioms Periods.Transport.Family.inclusion
#print axioms Periods.Transport.Truncation.bound
#print axioms Periods.Packet.packet_of_tests
#print axioms Periods.Heights.phintegral
#print axioms Periods.Heights.pure_rational
#print axioms Periods.Heights.liftrelations
#print axioms Periods.Heights.exact_coordinates
#print axioms Periods.Transport.quotient_of_samples
#print axioms Periods.Packet.recover
#print axioms Periods.Arithmetic.exact_at_scale
#print axioms Periods.Heights.finite_defect
#print axioms Periods.Subquotient.period_bound
#print axioms Periods.lower_bound_descends_from_closedBase
#print axioms Periods.Packet.PacketCoordinate.exact
#print axioms Periods.Graded.recover
#print axioms Periods.Graded.uniform
#print axioms Periods.NilpotentArc.logarithm
#print axioms Periods.NilpotentArc.integrate
#print axioms Periods.Packet.Weights.lifts
#print axioms Periods.Packet.Weights.image
#print axioms Periods.Packet.fixed_point
#print axioms Periods.Packet.Extension.equivariant
#print axioms Periods.Packet.Extension.remove
#print axioms Periods.Packet.TestData.remove
#print axioms Periods.Packet.Weights.lie_bracket
#print axioms Periods.Packet.Weights.lie_stable
#print axioms Periods.Packet.Weights.lie_conjugate
#print axioms Periods.Packet.TestData.member
#print axioms Periods.Packet.eventually_adequate
#print axioms Periods.Packet.PolynomialFrame.coefficients
#print axioms Periods.Transport.PolynomialSpace.induced
#print axioms Periods.Transport.PolynomialSpace.evaluation_zero
#print axioms Periods.Transport.Jets.Completion.chart
#print axioms Periods.Orbit.translates
#print axioms Periods.Orbit.receiving
#print axioms Periods.Orbit.small_basis
#print axioms Periods.Orbit.equation_basis
#print axioms Periods.Orbit.lie_frame
#print axioms Periods.Packet.Adapted.span
#print axioms Periods.Packet.FiltrationFrame.construct
#print axioms Periods.Orbit.Component.frequently
#print axioms Periods.Orbit.Component.small_equations
#print axioms Periods.Realization.Diagram.realize
#print axioms Periods.Realization.Generated.bound
#print axioms Periods.Transport.Fiber.evaluation
#print axioms Periods.Transport.Experiments.family
#print axioms Periods.Realization.Variation.differential
#print axioms Periods.Realization.Variation.project
#print axioms Periods.Realization.Realizations.main
#print axioms Periods.Realization.Realizations.fixed
#print axioms Periods.Realization.Realizations.allone
#print axioms Periods.Realization.Realizations.genus_two_bound
#print axioms Periods.Transport.LogChart.tangent_log
#print axioms Periods.Transport.LogChart.exponentiate
#print axioms Periods.Transport.LogChart.Image.germ
#print axioms Periods.Transport.LogChart.AnalyticData.localModel
#print axioms Periods.Packet.LinearSystem.spans
#print axioms Periods.Heights.circuit
#print axioms Periods.Transport.ReturnSequence.tail
#print axioms Periods.Transport.ReturnSequence.original_marking
#print axioms Periods.Transport.Covariant.transverse
#print axioms Periods.Realization.Diagram.descend
#print axioms Periods.Realization.Diagram.horizontal_of_germs
#print axioms Periods.Realization.Locus.derivative
#print axioms Periods.Realization.Paper.main
#print axioms Periods.Realization.Paper.finite
#print axioms Periods.Realization.Paper.allone
#print axioms Periods.Realization.Paper.equality
#print axioms Periods.Realization.Paper.example_twenty
#print axioms Periods.Transport.LocalDegree.tangent_eq
#print axioms Periods.Transport.LocalDegree.generators
#print axioms Periods.Transport.LogChart.AnalyticData.receives
#print axioms Periods.Transport.LogChart.back
#print axioms Periods.Orbit.Rational.transport_bases
#print axioms Periods.Transport.Original.transport
#print axioms Periods.Transport.Original.mttransport
#print axioms Periods.Transport.Scales.mttransport
#print axioms Periods.Realization.Paper.original
#print axioms Periods.Heights.array_le
#print axioms Periods.Heights.Entries.mul
#print axioms Periods.Heights.clears
#print axioms Periods.Heights.log_cleared
#print axioms Periods.Heights.Lifted.column_value
#print axioms Periods.Heights.liftrelations_matrix
#print axioms Periods.Heights.PolarizedFiber.pureheight
#print axioms Periods.Heights.PolarizedFiber.integral
#print axioms Periods.Heights.relativeheight
#print axioms Periods.Heights.TwoSquares.recover_formula
#print axioms Periods.Heights.allmorphismheights
#print axioms Periods.Heights.uniform_strata
#print axioms Periods.Torus.Bigrading.bounded
#print axioms Periods.LastBlock.Setup.lemma_5_2
#print axioms Periods.Transport.ReturnSequence.packetproved
#print axioms Periods.Realization.Paper.BPSS.field_eq
#print axioms Periods.Realization.Paper.semi_abelian
#print axioms Periods.Realization.Paper.allone_semi

#check Periods.theorem_1_1
#print axioms Periods.theorem_1_1
#print axioms Periods.Realization.Geometric.Realizations.theorem_1_1
#print axioms Periods.Realization.Geometric.Presentation.marking
#print axioms Periods.Realization.Geometric.Framed.chart
#print axioms Periods.Realization.Geometric.LocalChart.independent
#print axioms Periods.Realization.ArcLift.smooth
#print axioms Periods.Realization.ArcLift.arcs
#print axioms Periods.Realization.Affine.descend_marked
#print axioms Periods.Realization.Affine.construct
#print axioms Periods.Realization.Geometric.Realizations.lower
