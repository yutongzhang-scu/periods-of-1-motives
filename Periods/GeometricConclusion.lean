import Periods.GeometricMain
import Periods.ConstructMarking

/-! # The two conclusions with nonempty parameter charts

The assumptions concerned with generation are stated once for all
objects. The comparison square is pointwise in field embeddings.
Markings of the tensor subquotients, analytic coordinates on the locus,
arbitrary finite parameter enlargement, and change of markings are
consequences, not part of the input.
-/
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator
namespace Periods.Realization.Geometric
open Periods.Realization.Affine
variable {F : Ground} {N : Framed F}

namespace Framed
variable (C : N.Marking)

theorem chart [FinTrdeg ℚ F] {J : Type} [Fintype J] (extra : J → F) :
    ∃ q : LocalChart C, (∀ j, ∃ i, q.b i = extra j) ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range q.b)) F ∧
      AnalyticAt ℂ q.openSet.t q.x ∧ AnalyticAt ℂ q.openSet.read (tuple q.b N.obj.comparison) := by
  obtain ⟨p,l,h⟩ := parameters (Sum.elim C.coeff extra)
  obtain ⟨E,t,u,v⟩ := ArcLift.smooth k (tuple p.b N.obj.comparison)
  let q : LocalChart C := {
    I := p.index
    b := p.b
    select := fun i => l (.inl i)
    coeff := fun i => h (.inl i)
    B := E
    x := 0
    openSet := t }
  exact ⟨q,fun j => ⟨l (.inr j),h (.inr j)⟩,p.algebraic,u,v⟩

def LocalConclusion (N : Framed F) : Prop :=
  Nonempty N.Marking ∧
  (∀ G : N.Marking, Nonempty (LocalChart G)) ∧
  (∀ G : N.Marking, ∀ q : LocalChart G,
    q.comparison q.x = N.obj.comparison ∧ q.sigma q.x = N.obj.comparison ∧
      tangent N.obj.MT ≤ (fderiv ℂ q.phi q.x).toLinearMap.range)

end Framed

namespace Realizations
variable [IsAlgClosed F] (R : Realizations F)

/-- Long–Le Blanc, Lemmas 2.1–2.2, in the exact tensor realization
at each embedding. There is no analytic compatibility condition. -/
def ExactGeneration : Prop :=
  ∀ N, ∃ Y, ∃ p : Presentation (R.surface Y) (R.realize N), p.Natural

variable {R}

theorem ExactGeneration.generation (h : R.ExactGeneration) : R.Generation := by
  intro N
  obtain ⟨Y,p,_⟩ := h N
  exact ⟨Y,⟨p⟩⟩

theorem ExactGeneration.comparison (h : R.ExactGeneration) : R.Comparison :=
  fun A => h (R.sum A)

theorem local_result [FinTrdeg ℚ F] (gen : R.ExactGeneration)
    (point : R.SurfaceTheorem) (N : R.Objects) : (R.realize N).LocalConclusion := by
  obtain ⟨Y,p,nat⟩ := gen N
  obtain ⟨C,r,h⟩ := point Y
  rw [r.derivative] at h
  refine ⟨p.marking nat C,?_,?_⟩
  · intro G
    obtain ⟨q,_⟩ := Framed.chart G (fun _ : Fin 0 => (0 : F))
    exact ⟨q⟩
  · intro G q
    refine ⟨q.base.1,q.base.2,?_⟩
    change _ ≤ q.directions
    rw [q.derivative]
    exact p.differential nat (C := C) h G

theorem theorem_1_1 (andre : R.Andre) (gen : R.ExactGeneration)
    (point : FinTrdeg ℚ F → R.SurfaceTheorem) :
    (∀ N, (dimension (R.realize N).obj.MT : Cardinal) ≤
      Algebra.trdeg ℚ (periodField F (R.realize N).obj.comparison) ∧
      dimension (R.realize N).obj.MT = dimension (R.realize N).obj.Gal) ∧
    (FinTrdeg ℚ F → ∀ M : Geometry.System F, (R.system M).LocalConclusion) := by
  refine ⟨(main andre gen.generation gen.comparison point).1,?_⟩
  intro h M
  exact local_result gen (point h) (R.sum M)

end Realizations

/-- The relative algebraic closure in ℂ is algebraically closed. -/
instance closedField (F : Ground) : IsAlgClosed (closedBase F) :=
  show IsAlgClosed (algebraicClosure F ℂ) from IsAlgClosure.isAlgClosed F

theorem corollary_6_1 (F : Ground) {R : Realizations (closedBase F)}
    (gen : R.ExactGeneration) (point : FinTrdeg ℚ (closedBase F) → R.SurfaceTheorem)
    (N : R.Objects) :
    (dimension (R.realize N).obj.MT : Cardinal) ≤
      Algebra.trdeg ℚ (periodField F (R.realize N).obj.comparison) :=
  allone F gen.generation point N

end Periods.Realization.Geometric
