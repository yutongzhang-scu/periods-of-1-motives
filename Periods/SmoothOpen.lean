import Periods.LocusArcs

/-! # Smooth chart on the algebraic locus

The inputs are local parametrizations and inverse coordinates.
The chart is defined by maps and agreement of germs, without a
hypothesis on either tangent space. Arc lifting and differentiation
give the identification with all linearized polynomial relations.
-/
noncomputable section
open Filter Topology Matrix
open scoped Matrix.Norms.Operator
namespace Periods.Realization.Affine
variable {k : Ground} {ι : Type} [Fintype ι] {a : ι → ℂ}
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {x : B}

/-- A smooth local parametrization. The inverse coordinates may
be defined on a neighborhood in the ambient affine space. -/
structure SmoothOpen (k : Ground) (a : ι → ℂ) (x : B) where
  t : B → ι → ℂ
  read : (ι → ℂ) → B
  base : t x = a
  smooth : DifferentiableAt ℂ t x
  coord : DifferentiableAt ℂ read a
  left : read ∘ t =ᶠ[𝓝 x] id
  locus : ∀ᶠ z in 𝓝 x, ArcLift.Locus k a (t z)
  right : ∀ᶠ y in 𝓝 a, ArcLift.Locus k a y → t (read y) = y

namespace SmoothOpen
variable (p : SmoothOpen k a x)

omit [Fintype ι] in
theorem center : p.read a = x := by
  exact (congrArg p.read p.base.symm).trans p.left.eq_of_nhds

omit [Fintype ι] in
theorem entries (i : ι) (v : B) :
    fderiv ℂ (fun z => p.t z i) x v = fderiv ℂ p.t x v i := by
  have h := (hasFDerivAt_pi'.mp p.smooth.hasFDerivAt i).fderiv
  exact DFunLike.congr_fun h v

theorem tangent (v : B) : GenericTuple.Tangent k a (fderiv ℂ p.t x v) := by
  let t := p.t ∘ Branch.line x v
  have base : t 0 = a := by simp [t,p.base]
  have dt : HasDerivAt t (fderiv ℂ p.t x v) 0 := by
    have h : HasFDerivAt p.t (fderiv ℂ p.t x) (Branch.line x v 0) := by
      rw [Branch.line_zero]
      exact p.smooth.hasFDerivAt
    exact h.comp_hasDerivAt _ (Branch.line_deriv _ _)
  exact ArcLift.tangent base (hasDerivAt_pi.mp dt) ((Branch.line_tendsto x v).eventually p.locus)

theorem inverse (v : B) : fderiv ℂ p.read a (fderiv ℂ p.t x v) = v := by
  have d : DifferentiableAt ℂ p.read (p.t x) := by rw [p.base]; exact p.coord
  have e := p.left.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp x d p.smooth,p.base,fderiv_id] at e
  exact DFunLike.congr_fun e v

variable [Algebra.IsAlgebraic ℚ k]

theorem surj (v : ι → ℂ) (h : GenericTuple.Tangent k a v) :
    fderiv ℂ p.t x (fderiv ℂ p.read a v) = v := by
  obtain ⟨D,rfl⟩ := (GenericTuple.tangent_iff _ _).mp h
  obtain ⟨t,base,_,d,locus⟩ := ArcLift.arc k a D
  have ht := d.continuousAt.tendsto
  rw [base] at ht
  have eq : p.t ∘ (p.read ∘ t) =ᶠ[𝓝 0] t := by
    filter_upwards [ht.eventually p.right,locus] with z hz h using hz h
  have u : HasFDerivAt p.read (fderiv ℂ p.read a) (t 0) := by
    rw [base]; exact p.coord.hasFDerivAt
  have w : HasFDerivAt p.t (fderiv ℂ p.t x) ((p.read ∘ t) 0) := by
    rw [Function.comp_apply,base,p.center]; exact p.smooth.hasFDerivAt
  exact (w.comp_hasDerivAt _ (u.comp_hasDerivAt _ d)).unique (d.congr_of_eventuallyEq eq)

def chart : Chart k a x where
  t := p.t
  value := p.base
  regular := differentiableAt_pi.mp p.smooth
  inj := by
    intro v w h
    have e : fderiv ℂ p.t x v = fderiv ℂ p.t x w := by
      funext i
      rw [← p.entries,← p.entries]; exact congrFun h i
    exact (p.inverse v).symm.trans ((congrArg (fderiv ℂ p.read a) e).trans (p.inverse w))
  tangent := by
    intro v
    constructor
    · intro h
      exact ⟨fderiv ℂ p.read a v, (funext (fun i => p.entries i _)).trans (p.surj v h)⟩
    · rintro ⟨u,rfl⟩
      simpa only [p.entries] using p.tangent u

end SmoothOpen
end Periods.Realization.Affine
