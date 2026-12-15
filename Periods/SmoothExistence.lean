import Periods.AnalyticStraightening

/-! # Every finite tuple has a smooth chart on its own algebraic locus

Choose a finite set of generators of the ideal of relations. Its
analytic Jacobian has kernel equal to the space of derivations on the
tuple. Every vector in this kernel is realized by an actual arc in
the zero set. Straightening therefore supplies the desired chart.
-/
noncomputable section
open Filter Topology MvPolynomial
namespace Periods.Realization.ArcLift
variable {k : Ground} {ι : Type} [Fintype ι] {x : ι → ℂ}

theorem poly_regular (p : MvPolynomial ι k) :
    AnalyticAt ℂ (fun y : ι → ℂ => aeval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact analyticAt_const
  | add p q h g => simp only [map_add]; exact h.add g
  | mul_X p i h =>
    simp only [map_mul,aeval_X]
    exact h.mul ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt _)

def locusIdeal (k : Ground) (x : ι → ℂ) :=
  RingHom.ker (aeval x : MvPolynomial ι k →ₐ[k] ℂ).toRingHom

theorem equations (k : Ground) (x : ι → ℂ) :
    ∃ (s : Finset (MvPolynomial ι k)) (f : (ι → ℂ) → s → ℂ),
      AnalyticAt ℂ f x ∧ f x = 0 ∧ (∀ y, f y = 0 ↔ Locus k x y) ∧
      (∀ v, fderiv ℂ f x v = 0 → GenericTuple.Tangent k x v) := by
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (locusIdeal k x)
  have gen : Ideal.span (s : Set (MvPolynomial ι k)) = locusIdeal k x := hs
  let f := fun (y : ι → ℂ) (q : s) => aeval y q.val
  have af : AnalyticAt ℂ f x :=
    AnalyticAt.pi (f := fun q : s => fun y : ι → ℂ => aeval y q.val)
      fun q => poly_regular q.val
  have mem (q : s) : aeval x q.val = 0 := by
    change q.val ∈ locusIdeal k x
    rw [← gen]
    exact Ideal.subset_span q.property
  refine ⟨s,f,af,funext mem,fun y => ⟨fun h => ?_,fun h => funext (fun q => h _ (mem q))⟩,
    fun v hv => ?_⟩
  · change locusIdeal k x ≤ locusIdeal k y
    rw [← gen]
    exact Ideal.span_le.mpr (fun q hq => congrFun h ⟨q,hq⟩)
  · change locusIdeal k x ≤ RingHom.ker (GenericTuple.deformation k x v)
    rw [← gen]
    apply Ideal.span_le.mpr
    intro q hq
    let a := Branch.line x v
    have b : a 0 = x := Branch.line_zero _ _
    have d : HasDerivAt a v 0 := Branch.line_deriv _ _
    have df : HasFDerivAt f (fderiv ℂ f x) (a 0) := by rw [b]; exact af.differentiableAt.hasFDerivAt
    have e := hasDerivAt_pi.mp (df.comp_hasDerivAt 0 d) (⟨q,hq⟩ : s)
    rw [hv] at e
    exact TrivSqZeroExt.ext ((GenericTuple.base k x v q).trans (mem ⟨q,hq⟩))
      ((polynomial_speed k b (hasDerivAt_pi.mp d) q).unique e)

theorem smooth (k : Ground) [Algebra.IsAlgebraic ℚ k] (x : ι → ℂ) :
    ∃ E : Submodule ℂ (ι → ℂ), ∃ p : Affine.SmoothOpen k x (0:E),
      AnalyticAt ℂ p.t 0 ∧ AnalyticAt ℂ p.read x := by
  obtain ⟨s,f,af,hx,loc,tan⟩ := equations k x
  have arcs (v : ι → ℂ) (hv : fderiv ℂ f x v = 0) :
      ∃ a : ℂ → ι → ℂ, a 0 = x ∧ HasDerivAt a v 0 ∧ ∀ᶠ z in 𝓝 0, f (a z) = 0 := by
    obtain ⟨D,rfl⟩ := (GenericTuple.tangent_iff x v).mp (tan v hv)
    obtain ⟨a,b,_,d,eq⟩ := arc k x D
    exact ⟨a,b,d,eq.mono (fun z hz => (loc (a z)).mpr hz)⟩
  obtain ⟨t,r,h,at',ar,l,im,ri⟩ := straighten af hx arcs
  exact ⟨(fderiv ℂ f x).ker,⟨t,r,h,at'.differentiableAt,ar.differentiableAt,l,
    im.mono (fun _ hy => (loc _).mp hy),
    ri.mono (fun _ hy e => hy ((loc _).mpr e))⟩,at',ar⟩

end Periods.Realization.ArcLift
