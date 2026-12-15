import Periods.ConnectionMain
import Periods.OriginalProof

/-! # Two proof routes for a realized category over a geometric base

The inputs of the geometric and the packet routes are displayed
separately. See EXTERNAL_RESULTS.md for the provenance and scope
of the various hypotheses. -/
noncomputable section
namespace Periods.Realization.Paper
open Realization
open scoped Matrix.Norms.Operator

variable {F : Ground} {R : Realizations (closedBase F)}

structure ExternalInput {F : Ground} (R : Realizations (closedBase F)) where
  andre : R.Andre
  tannakian : R.Tannakian
  charts : FinTrdeg ℚ (closedBase F) → Charts R
  surfaces : FinTrdeg ℚ (closedBase F) → Surfaces (closedBase F)
  pairs : ∀ h i, Nonempty ((surfaces h).PairWithConnection (charts h i))
  pointwise : ∀ h, (surfaces h).Pointwise

theorem ExternalInput.main (e : ExternalInput R) :
    Prediction R ∧ ∀ h, DifferentialConclusion R (e.charts h) :=
  via_connections e.andre e.tannakian e.charts e.surfaces e.pairs e.pointwise

theorem ExternalInput.allone (e : ExternalInput R) (N : R.Objects) :
    (dimension (R.obj N).MT : Cardinal) ≤
      Algebra.trdeg ℚ (periodField F (R.obj N).comparison) :=
  lower_bound_descends_from_closedBase F _ _
    (e.main.1 N).1

/-- Differential statement in the chosen chart. -/
theorem ExternalInput.differential (e : ExternalInput R) (h : FinTrdeg ℚ (closedBase F))
    (i : R.Sums) :
    (e.charts h i).chart.C (e.charts h i).x = (R.gen i).M.comparison ∧
      (e.charts h i).chart.σ (e.charts h i).x = (R.gen i).M.comparison ∧
      tangent (R.gen i).M.MT ≤
        (fderiv ℂ (e.charts h i).comparisonRatio (e.charts h i).x).toLinearMap.range :=
  (e.main.2 h i)

/-- The original packet proof uses the same realization functors. -/
structure OriginalExternalInput {F : Ground} (R : Realizations (closedBase F)) where
  carlson : Transport.LogChart.Carlson
  andre : R.Andre
  tannakian : R.Tannakian
  charts : FinTrdeg ℚ (closedBase F) → Charts R
  markings : ∀ h i, Marking (R.gen i) (charts h i)
  estimates : ∀ h i, (markings h i).Inputs

theorem OriginalExternalInput.main (e : OriginalExternalInput R) :
    Prediction R ∧ ∀ h, DifferentialConclusion R (e.charts h) :=
  original e.carlson e.andre e.tannakian e.charts e.markings e.estimates

end Periods.Realization.Paper
