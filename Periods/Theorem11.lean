import Periods.GeometricConclusion

/-! # Theorem 1.1 of Zhang and Yang, in realization coordinates

This is the public entry point. The three assumptions are explicit
theorem parameters. Their mathematical scope is described in
EXTERNAL_RESULTS.md. The second assertion permits all markings and
all local charts, and includes the existence of such choices.
-/
noncomputable section
open scoped Matrix.Norms.Operator

namespace Periods
open Realization Realization.Geometric

theorem theorem_1_1 {F : Ground} [IsAlgClosed F]
    (R : Realization.Geometric.Realizations F)
    (andre : R.Andre)
    (generation : R.ExactGeneration)
    (surface : FinTrdeg ℚ F → R.SurfaceTheorem) :
    (∀ N : R.Objects,
      (dimension (R.realize N).obj.MT : Cardinal) ≤
        Algebra.trdeg ℚ (periodField F (R.realize N).obj.comparison) ∧
      dimension (R.realize N).obj.MT = dimension (R.realize N).obj.Gal) ∧
    (FinTrdeg ℚ F → ∀ M : Geometry.System F,
      Nonempty (R.system M).Marking ∧
      (∀ C : (R.system M).Marking, Nonempty (LocalChart C)) ∧
      (∀ C : (R.system M).Marking, ∀ q : LocalChart C,
        q.comparison q.x = (R.system M).obj.comparison ∧
        q.sigma q.x = (R.system M).obj.comparison ∧
        tangent (R.system M).obj.MT ≤
          (fderiv ℂ (fun y => (q.comparison y)⁻¹ * q.sigma y) q.x).toLinearMap.range)) :=
  Realization.Geometric.Realizations.theorem_1_1 andre generation surface

end Periods
