import Periods.ComparisonGerms
import Periods.FullKernel

/-! # The two assertions of Theorem 1.1

The alternative proof uses Long–Le Blanc, Prop. 4.1 on the generating
surface system. The passage to an arbitrary specified sum uses naturality
of analytic comparison. Passage to the full tensor category only uses
the fiber functors at the selected point. The latter descent does not
require spreading a general Nori subquotient. -/
noncomputable section
open Filter Topology Module
open scoped Matrix.Norms.Operator
namespace Periods.Realization

variable {F : Ground} {n : Type} [Fintype n] [DecidableEq n]
  {N : Object n} {M : SumRealization}

namespace Locus
variable (p : Locus F N)

def comparisonRatio (z : p.B) := (p.chart.C z)⁻¹ * p.chart.σ z

theorem ratio_germ : p.comparisonRatio =ᶠ[𝓝 p.x] p.Φ := by
  have hc : ContinuousAt (fun y => (p.chart.C y).det) p.x :=
    (continuous_id.matrix_det.continuousAt).comp p.chart.comparison.continuousAt
  have hu : (p.chart.C p.x).det ≠ 0 := by rw [p.chart.base]; exact N.iso.ne_zero
  filter_upwards [hc.eventually_ne hu,p.chart.product] with y hy he
  change p.chart.C y * p.Φ y = p.chart.σ y at he
  unfold comparisonRatio
  rw [← he, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hy)]

theorem derivative :
    (fderiv ℂ p.comparisonRatio p.x).toLinearMap.range = p.directions := by
  rw [p.ratio_germ.fderiv_eq]
  rfl

/-- In particular this conclusion is independent of the choice of
smooth affine open and local coordinates for a fixed connection. -/
theorem same_directions (q : Locus F N) (h : p.change = q.change) :
    (fderiv ℂ p.comparisonRatio p.x).toLinearMap.range =
    (fderiv ℂ q.comparisonRatio q.x).toLinearMap.range := by
  rw [p.derivative,q.derivative,p.form,q.form,h]

end Locus

theorem Generated.from_directions (g : Generated F M N) (p : Locus F M.M)
    (h : tangent M.M.MT ≤ p.directions) :
    (dimension N.MT : Cardinal) ≤ Algebra.trdeg ℚ (periodField F N.comparison) := by
  obtain ⟨Q,periods,action⟩ := g.diagram.realize
  have b := Q.period_bound M.M.iso p.change (h.trans_eq p.form)
  rw [periods,action,g.image] at b
  exact b

namespace Paper
variable (R : Realizations F)

/-- The selected analytic charts on the K₀-loci may be specified in
advance. The surface chart used for an individual sum can be different. -/
abbrev Charts := ∀ i, Locus F (R.gen i).M

/-- The two conclusions of the paper in the coordinates of the Betti
and de Rham fiber functors. -/
def Prediction : Prop :=
  ∀ N, (dimension (R.obj N).MT : Cardinal) ≤
    Algebra.trdeg ℚ (periodField F (R.obj N).comparison) ∧
    dimension (R.obj N).MT = dimension (R.obj N).Gal

def DifferentialConclusion (q : Charts R) : Prop :=
  ∀ i, (q i).chart.C (q i).x = (R.gen i).M.comparison ∧
    (q i).chart.σ (q i).x = (R.gen i).M.comparison ∧
    tangent (R.gen i).M.MT ≤
      (fderiv ℂ (q i).comparisonRatio (q i).x).toLinearMap.range

variable {R} {S : Surfaces F}

/-- Pointwise form. This works for any marked sum with the indicated
comparison squares, even before choosing the rest of the category. -/
theorem differential (inc : S.Pointwise) {q : Locus F N} (g : S.SpreadPair q) :
    q.chart.C q.x = N.comparison ∧ q.chart.σ q.x = N.comparison ∧
      tangent N.MT ≤ (fderiv ℂ q.comparisonRatio q.x).toLinearMap.range := by
  rw [q.derivative]
  exact ⟨q.values.1,q.values.2.1,g.compatible.differential inc⟩

/-- Both assertions for finite transcendence degree. The only
differential inclusion used as input concerns the curve-pair systems.
The term `pairs` is exact functoriality and naturality on a common model. -/
theorem finite (andre : R.Andre) (tann : R.Tannakian)
    (q : Charts R) (pairs : ∀ i, Nonempty (S.SpreadPair (q i))) (inc : S.Pointwise) :
    Prediction R ∧ DifferentialConclusion R q := by
  constructor
  · intro N
    obtain ⟨i,⟨g⟩⟩ := tann N
    obtain ⟨u⟩ := pairs i
    exact ⟨g.from_directions (q i) (u.compatible.differential inc),
      congrArg dimension (andre N)⟩
  · intro i
    obtain ⟨g⟩ := pairs i
    exact differential inc g

/-- Main result. No choice of surface or parameter chart is required
when the transcendence degree of the defining field is infinite. -/
theorem main (andre : R.Andre) (tann : R.Tannakian)
    (q : FinTrdeg ℚ F → Charts R) (surfaces : FinTrdeg ℚ F → Surfaces F)
    (pairs : ∀ h i, Nonempty ((surfaces h).SpreadPair (q h i)))
    (inc : ∀ h, (surfaces h).Pointwise) :
    Prediction R ∧ ∀ h, DifferentialConclusion R (q h) := by
  by_cases h : FinTrdeg ℚ F
  · have t := finite andre tann (q h) (pairs h) (inc h)
    exact ⟨t.1,fun _ => t.2⟩
  · exact ⟨fun N => ⟨infinite_base F _ _ h,congrArg dimension (andre N)⟩,
      fun hf => (h hf).elim⟩

theorem allone (F : Ground) {R : Realizations (closedBase F)}
    (andre : R.Andre) (tann : R.Tannakian)
    (q : FinTrdeg ℚ (closedBase F) → Charts R)
    (surfaces : FinTrdeg ℚ (closedBase F) → Surfaces (closedBase F))
    (pairs : ∀ h i, Nonempty ((surfaces h).SpreadPair (q h i)))
    (inc : ∀ h, (surfaces h).Pointwise) (N : R.Objects) :
    (dimension (R.obj N).MT : Cardinal) ≤ Algebra.trdeg ℚ (periodField F (R.obj N).comparison) :=
  lower_bound_descends_from_closedBase F _ _ ((main andre tann q surfaces pairs inc).1 N).1

theorem equality [Algebra.IsAlgebraic ℚ F] (andre : R.Andre) (tann : R.Tannakian)
    (q : Charts R) (pairs : ∀ i, Nonempty (S.SpreadPair (q i))) (inc : S.Pointwise)
    (N : R.Objects)
    (torsor : Algebra.trdeg F (IntermediateField.adjoin F (entries (R.obj N).comparison)) ≤
      (dimension (R.obj N).Gal : Cardinal)) :
    Algebra.trdeg ℚ (periodField F (R.obj N).comparison) = dimension (R.obj N).MT := by
  rw [← andre N] at torsor
  exact equality_of_torsor _ _ _ ((finite andre tann q pairs inc).1 N).1 torsor

variable {G : Type} [AddCommGroup G] [Module ℂ G] {g r s : ℕ}

theorem full_kernel (h : Prediction R) (N : R.Objects)
    (p : FullKernel (R.obj N).MT G g r s) (similitudes : finrank ℂ G = 2*g^2 + g + 1) :
    (fullDimension g r s : Cardinal) ≤ Algebra.trdeg ℚ (periodField F (R.obj N).comparison) := by
  rw [← p.dimension_eq similitudes]
  exact (h N).1

theorem example_twenty (h : Prediction R) (N : R.Objects)
    (p : FullKernel (R.obj N).MT G 2 1 1) (similitudes : finrank ℂ G = 11) :
    20 ≤ Algebra.trdeg ℚ (periodField F (R.obj N).comparison) := by
  simpa only [genus_two,Nat.cast_ofNat] using full_kernel h N p similitudes

end Paper
end Periods.Realization
