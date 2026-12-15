import Periods.MarkingIndependence

/-! # Theorem 1.1 for realizations indexed by Deligne 1-motives

The external pointwise comparison concerns only finite packages of
smooth affine curve pairs with a Tate summand. The proof for a given
sum of 1-motives takes arbitrary parameter coordinates and an arbitrary
smooth chart with inverse coordinates on the ordinary algebraic locus.
-/
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator
namespace Periods.Realization.Geometric
open Periods.Realization.Affine

abbrev k : Ground := algebraicClosure ℚ ℂ

variable {F : Ground} {M N : Framed F}

/-- Coordinates on an open of the k-locus, with any extra parameters.
The marking itself only uses the indicated subtuple. -/
structure LocalChart (C : M.Marking) where
  I : Type
  [finite : Fintype I]
  b : I → F
  select : C.I → I
  coeff : ∀ i, b (select i) = C.coeff i
  B : Type
  [norm : NormedAddCommGroup B]
  [space : NormedSpace ℂ B]
  x : B
  openSet : SmoothOpen k (tuple b M.obj.comparison) x

attribute [instance] LocalChart.finite LocalChart.norm LocalChart.space

namespace LocalChart
variable {C : M.Marking} (q : LocalChart C)

def comparison := q.openSet.chart.analyticMatrix C q.select
def sigma := q.openSet.chart.matrix
def phi (z : q.B) := (q.comparison z)⁻¹ * q.sigma z
def directions := (fderiv ℂ q.phi q.x).toLinearMap.range

theorem base : q.comparison q.x = M.obj.comparison ∧ q.sigma q.x = M.obj.comparison :=
  ⟨q.openSet.chart.analytic_base C q.select q.coeff,q.openSet.chart.matrix_base⟩

theorem center : q.phi q.x = 1 := by
  rw [phi,q.base.1,q.base.2,Matrix.nonsing_inv_mul _ M.obj.iso]

theorem derivative : q.directions = accessible C :=
  q.openSet.chart.directions C q.select M.obj.iso q.coeff

theorem independent [FinTrdeg ℚ F] {G : M.Marking} (r : LocalChart G) :
    q.directions = r.directions := by
  rw [q.derivative,r.derivative,Framed.accessible_eq C G]

end LocalChart

/-- The chosen fiber functors, with a single base comparison and a
choice of Betti basis at each embedding. The joint system attached
to Y is Q(1) and the direct sum of H²(Yᵢ)(1), realized via the duals
of the relative curves. The underlying category comes from the
external realization theorem. -/
structure Realizations (F : Ground) [IsAlgClosed F] where
  Objects : Type 1
  realize : Objects → Framed F
  sum : Geometry.System F → Objects
  joint : Geometry.Suspension F → Objects

namespace Realizations
variable [IsAlgClosed F] (R : Realizations F)

abbrev system (A : Geometry.System F) := R.realize (R.sum A)
abbrev surface (Y : Geometry.Suspension F) := R.realize (R.joint Y)

def Andre : Prop := ∀ N, (R.realize N).obj.MT = (R.realize N).obj.Gal

/-- Long–Le Blanc, Lemmas 2.1–2.2 and exact Tannakian realization.
Only the chosen fiber is used for a general Nori object. -/
def Generation : Prop :=
  ∀ N, ∃ Y, Nonempty (Presentation (R.surface Y) (R.realize N))

/-- Tensor generation for Deligne sums, with naturality of the
realization maps at each embedding. No spread of an arrow occurs. -/
def Comparison : Prop :=
  ∀ A, ∃ Y, ∃ p : Presentation (R.surface Y) (R.system A), p.Natural

/-- Long–Le Blanc §3 and Proposition 4.1, in the interior marking of
their surface system. This is the only period input in the proof. -/
def SurfaceTheorem : Prop :=
  ∀ Y, ∃ C : (R.surface Y).Marking, ∃ q : LocalChart C,
    tangent (R.surface Y).obj.MT ≤ q.directions

def DifferentialConclusion : Prop :=
  ∀ A, ∀ G : (R.system A).Marking, ∀ q : LocalChart G,
    q.comparison q.x = (R.system A).obj.comparison ∧
    q.sigma q.x = (R.system A).obj.comparison ∧
    tangent (R.system A).obj.MT ≤ (fderiv ℂ q.phi q.x).toLinearMap.range

variable {R}

theorem lower (gen : R.Generation) (point : R.SurfaceTheorem) (N : R.Objects) :
    (R.realize N).Lower := by
  obtain ⟨Y,⟨p⟩⟩ := gen N
  obtain ⟨C,q,h⟩ := point Y
  rw [q.derivative] at h
  exact p.lower (C := C) h

theorem differential [FinTrdeg ℚ F] (comp : R.Comparison) (point : R.SurfaceTheorem) :
    R.DifferentialConclusion := by
  intro A G q
  obtain ⟨Y,p,nat⟩ := comp A
  obtain ⟨C,r,h⟩ := point Y
  rw [r.derivative] at h
  refine ⟨q.base.1,q.base.2,?_⟩
  change _ ≤ q.directions
  rw [q.derivative]
  exact p.differential nat (C := C) h G

theorem main (andre : R.Andre) (gen : R.Generation) (comp : R.Comparison)
    (point : FinTrdeg ℚ F → R.SurfaceTheorem) :
    (∀ N, (R.realize N).Prediction) ∧ (FinTrdeg ℚ F → R.DifferentialConclusion) := by
  constructor
  · intro N
    refine ⟨?_,congrArg dimension (andre N)⟩
    by_cases h : FinTrdeg ℚ F
    · exact lower gen (point h) N
    · exact infinite_base F _ _ h
  · intro h
    exact differential comp (point h)

theorem equality [Algebra.IsAlgebraic ℚ F] (andre : R.Andre) (gen : R.Generation)
    (point : R.SurfaceTheorem) (N : R.Objects)
    (torsor : Algebra.trdeg F (IntermediateField.adjoin F (entries (R.realize N).obj.comparison))
      ≤ (dimension (R.realize N).obj.Gal : Cardinal)) :
    Algebra.trdeg ℚ (periodField F (R.realize N).obj.comparison) =
      dimension (R.realize N).obj.MT := by
  rw [← andre N] at torsor
  exact equality_of_torsor _ _ _ (lower gen point N) torsor

end Realizations

/-- Base change of the numerical assertion, keeping the Betti basis
and extending the original de Rham basis. -/
theorem allone (F : Ground) [IsAlgClosed (closedBase F)]
    {R : Realizations (closedBase F)} (gen : R.Generation)
    (point : FinTrdeg ℚ (closedBase F) → R.SurfaceTheorem) (N : R.Objects) :
    (dimension (R.realize N).obj.MT : Cardinal) ≤
      Algebra.trdeg ℚ (periodField F (R.realize N).obj.comparison) := by
  apply lower_bound_descends_from_closedBase
  by_cases h : FinTrdeg ℚ (closedBase F)
  · exact Realizations.lower gen (point h) N
  · exact infinite_base _ _ _ h

end Periods.Realization.Geometric
