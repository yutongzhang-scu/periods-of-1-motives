import Periods.GeometricRealizations

/-! # Independence of the analytic representative

Two local markings with the same base comparison define the same
linear map on restrictions of absolute derivations, even when their
parameter tuples and local domains differ.
-/
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.Operator
namespace Periods.Realization.Geometric.Framed
open Periods.Realization.Affine Branch

variable {F : Ground} {M : Framed F} (C G : M.Marking)
  {D : AmbientDer} {p : Parameters F} (a : Arc p D)
  (s : C.I → p.index) (t : G.I → p.index)
  (hs : ∀ i, p.b (s i) = C.coeff i) (ht : ∀ i, p.b (t i) = G.coeff i)

include hs ht in
theorem on_arc : C.onArc a s =ᶠ[𝓝 0] G.onArc a t := by
  have an : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i k, AnalyticAt ℂ (fun y => C.onArc a s y i k) z :=
    eventually_all.mpr fun i => eventually_all.mpr fun k =>
      (C.arc_analytic a s hs i k).eventually_analyticAt
  have gn : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i k, AnalyticAt ℂ (fun y => G.onArc a t y i k) z :=
    eventually_all.mpr fun i => eventually_all.mpr fun k =>
      (G.arc_analytic a t ht i k).eventually_analyticAt
  obtain ⟨U,op,conn,hx,w,locus,analytic⟩ := a.open_near
    ((an.and gn).and ((C.arc_recognized a s hs).and (G.arc_recognized a t ht)))
  have ac : Hol U (C.onArc a s) := fun i k z hz => (w z hz).1.1 i k
  have gc : Hol U (G.onArc a t) := fun i k z hz => (w z hz).1.2 i k
  have det : IsUnit (C.onArc a s 0).det := by rw [C.arc_base a s hs]; exact M.obj.iso
  have b : C.onArc a s 0 * betti 1 = G.onArc a t 0 := by
    rw [bone, Matrix.mul_one,C.arc_base a s hs,G.arc_base a t ht]
  have e := rational_continuation op conn hx a.bad (a.hol analytic) a.good ac gc 1 det b
    (by
      intro z hz
      obtain ⟨ι,hι⟩ := a.at_generic locus hz
      have ha : Rebase (M.comparisonAt ι) (C.onArc a s z) := (w z hz.1).2.1 ι hι
      have hg : Rebase (M.comparisonAt ι) (G.onArc a t z) := (w z hz.1).2.2 ι hι
      obtain ⟨g,_,_,_,eg⟩ := ha.symm.trans hg
      exact ⟨g,eg.symm⟩)
  filter_upwards [op.eventually_mem hx] with z hz
  simpa only [bone, Matrix.mul_one] using e z hz

variable [FinTrdeg ℚ F]

theorem change_eq (D : AmbientDer) :
    C.change (restrictDer F D) = G.change (restrictDer F D) := by
  obtain ⟨p,j,h⟩ := parameters (Sum.elim C.coeff G.coeff)
  obtain ⟨a⟩ := ArcLift.arcs F p D
  let s := fun i => j (.inl i)
  let t := fun i => j (.inr i)
  have hs : ∀ i, p.b (s i) = C.coeff i := fun i => h (.inl i)
  have ht : ∀ i, p.b (t i) = G.coeff i := fun i => h (.inr i)
  exact (C.arc_velocity a s hs).unique (G.arc_velocity a t ht) (on_arc C G a s t hs ht)

theorem accessible_eq : accessible C = accessible G := by
  have e : theta F M.obj.comparison C.change = theta F M.obj.comparison G.change := by
    apply LinearMap.ext
    intro D
    change _ * (_ - C.change _) = _ * (_ - G.change _)
    rw [change_eq C G]
  exact congrArg LinearMap.range e

end Periods.Realization.Geometric.Framed
