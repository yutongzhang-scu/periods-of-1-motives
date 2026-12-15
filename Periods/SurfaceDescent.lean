import Periods.HorizontalDescent
import Periods.RealizedMain

/-! # Descent from the independently established comparison for surfaces

Long and Le Blanc, *The Grothendieck–André period conjecture for
arbitrary 1-motives*, 2612.01652v1, Lemmas 2.1 and 2.2, §3, Proposition
4.1. Their generator is Q(1) plus duals of curve-pair realizations,
realized by smooth affine surfaces. Its Hodge indices need not be those
of the original 1-motive. The numerical theorem of that paper is not
an input. The analytic inclusion is used only on its generating systems.
-/
noncomputable section
open Module Filter Topology
open scoped Matrix.Norms.Operator
namespace Periods.Realization
open Transport

variable {F : Ground} {m n : Type} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {N : Object n} {P : Object m}

/-- At a smooth generic point a tangent vector is the restriction of an
ambient derivation. The comparison is horizontal for the Gauss–Manin
connection. The two maps C, σ and their equalities are part of the
analytic chart, so the derivative formula is proved by the product rule. -/
structure Locus (F : Ground) {m : Type} [Fintype m] [DecidableEq m] (P : Object m) where
  B : Type
  [norm : NormedAddCommGroup B]
  [space : NormedSpace ℂ B]
  [fd : FiniteDimensional ℂ B]
  x : B
  Φ : B → Sq m
  connection : FlatConnection F m
  chart : ComparisonChart connection P.comparison Φ x

attribute [instance] Locus.norm Locus.space Locus.fd

namespace Locus
variable (p : Locus F P)

def change := p.connection.differential P.comparison

def directions := (fderiv ℂ p.Φ p.x).toLinearMap.range

theorem form : p.directions = (theta F P.comparison p.change).range :=
  p.chart.tangent P.iso

theorem values : p.chart.C p.x = P.comparison ∧ p.chart.σ p.x = P.comparison ∧ p.Φ p.x = 1 :=
  ⟨p.chart.base,p.chart.value,p.chart.identity P.iso⟩

theorem rank (h : tangent P.MT ≤ p.directions) :
    dimension P.MT ≤ finrank ℂ p.directions ∧ finrank ℂ p.directions ≤ finrank ℂ p.B :=
  ⟨Submodule.finrank_mono h,LinearMap.finrank_range_le _⟩

end Locus

/-- The list of marked generating systems, parametrized by the relevant
surface families and the chosen interior charts of Long–Le Blanc §3.
Its object, field, and base point are shared by the two external inputs. -/
structure Surfaces (F : Ground) where
  families : Type
  index : families → Type
  [f : ∀ i, Fintype (index i)]
  [d : ∀ i, DecidableEq (index i)]
  V : ∀ i, Object (index i)
  locus : ∀ i, Locus F (V i)

attribute [instance] Surfaces.f Surfaces.d

namespace Surfaces
variable (S : Surfaces F)

/-- Proposition 4.1, restricted to the smooth affine surface systems.
The identity at x identifies Ω with dΦ there. See EXTERNAL_RESULTS.md. -/
def Pointwise : Prop :=
  ∀ i, tangent (S.V i).MT ≤ (S.locus i).directions

/-- A tensor generator and a commuting pair of exact fiber-functor
squares, with the image property for the Mumford–Tate representation. -/
structure Generates (N : Object n) where
  i : S.families
  word : Word
  rank : ℕ
  maps : Diagram F (word.eval (S.V i).comparison (S.V i).iso).tensor
    (tangent (S.V i).MT) N.comparison (Fin rank)
  surj : maps.onQuot.range = tangent N.MT

/-- For an actual sum of 1-motives, require the de Rham morphisms to
be horizontal after spreading. No horizontality of arbitrary choices
of sections or extensions of quotient maps is used. -/
structure GeneratesFamily (q : Locus F N) extends S.Generates N where
  horizontal : maps.Horizontal (S.locus i).change q.change

variable {S} (inc : S.Pointwise)

include inc in
theorem lift (i : S.families) : tangent (S.V i).MT ≤
    (theta F (S.V i).comparison (S.locus i).change).range :=
  (inc i).trans_eq (S.locus i).form

include inc in
theorem Generates.lower (p : S.Generates N) :
    (dimension N.MT : Cardinal) ≤ Algebra.trdeg ℚ (periodField F N.comparison) := by
  obtain ⟨Q,periods,action⟩ := p.maps.realize
  have h := Q.period_bound (S.V p.i).iso (S.locus p.i).change (lift inc p.i)
  rw [periods,action,p.surj] at h
  exact h

include inc in
theorem GeneratesFamily.differential {q : Locus F N} (p : S.GeneratesFamily q) :
    tangent N.MT ≤ q.directions := by
  rw [← p.surj,q.form]
  exact p.maps.descend p.horizontal (S.V p.i).iso (lift inc p.i)

include inc in
theorem GeneratesFamily.rank_bounds {q : Locus F N} (p : S.GeneratesFamily q) :
    dimension N.MT ≤ finrank ℂ q.directions ∧ finrank ℂ q.directions ≤ finrank ℂ q.B :=
  q.rank (p.differential inc)

end Surfaces

namespace Realizations
variable (R : Realizations F)

/-- The geometric data needed only in the finite transcendence degree
case. The first generation statement is used for objects, the second
for sums in specified smooth charts. -/
structure CurvePairs where
  systems : Surfaces F
  generation : ∀ N, Nonempty (systems.Generates (R.obj N))
  base : ∀ i, Locus F (R.gen i).M
  compatible : ∀ i, Nonempty (systems.GeneratesFamily (base i))

def SurfaceInputs : Prop :=
  FinTrdeg ℚ F → ∃ p : R.CurvePairs, p.systems.Pointwise

theorem period_bound (a : R.Andre) (input : R.SurfaceInputs) (N : R.Objects) :
    (dimension (R.obj N).MT : Cardinal) ≤ Algebra.trdeg ℚ (periodField F (R.obj N).comparison) ∧
      dimension (R.obj N).MT = dimension (R.obj N).Gal := by
  refine ⟨?_,congrArg dimension (a N)⟩
  by_cases hf : FinTrdeg ℚ F
  · obtain ⟨p,h⟩ := input hf
    obtain ⟨q⟩ := p.generation N
    exact q.lower h
  · exact infinite_base F _ _ hf

theorem CurvePairs.differential {R : Realizations F} (p : R.CurvePairs)
    (inc : p.systems.Pointwise) (i : R.Sums) :
    let q := p.base i
    q.chart.C q.x = (R.gen i).M.comparison ∧ q.chart.σ q.x = (R.gen i).M.comparison ∧
      tangent (R.gen i).M.MT ≤ (fderiv ℂ q.Φ q.x).toLinearMap.range := by
  obtain ⟨u⟩ := p.compatible i
  exact ⟨(p.base i).values.1,(p.base i).values.2.1,u.differential inc⟩

theorem allone_surface (F : Ground) (R : Realizations (closedBase F))
    (andre : R.Andre) (input : R.SurfaceInputs) (N : R.Objects) :
    (dimension (R.obj N).MT : Cardinal) ≤ Algebra.trdeg ℚ (periodField F (R.obj N).comparison) :=
  lower_bound_descends_from_closedBase F _ _ (R.period_bound andre input N).1

theorem equality_surface [Algebra.IsAlgebraic ℚ F] (andre : R.Andre)
    (input : R.SurfaceInputs) (N : R.Objects)
    (torsor : Algebra.trdeg F (IntermediateField.adjoin F (entries (R.obj N).comparison)) ≤
      (dimension (R.obj N).Gal : Cardinal)) :
    Algebra.trdeg ℚ (periodField F (R.obj N).comparison) = dimension (R.obj N).MT := by
  rw [← andre N] at torsor
  exact equality_of_torsor _ _ _ (R.period_bound andre input N).1 torsor

end Realizations
end Periods.Realization
