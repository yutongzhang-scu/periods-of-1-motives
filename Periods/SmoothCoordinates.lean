import Periods.BranchMain

/-! # Tangents of the ordinary locus of (b, P)

An affine tuple has a precise ideal of relations over the algebraic
numbers. A smooth chart at the marked point is used via the differential
of the tuple, identifying the tangent space with the dual-number
solutions of those relations. We construct the lift from derivations
and compute the differential of the two matrix coordinates.
-/
noncomputable section
open Filter Topology Matrix
open scoped Matrix.Norms.Operator
namespace Periods.Realization.Affine
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {x : B}
  {m : Type} [Fintype m] [DecidableEq m]
  {C σ : B → Sq m}

omit [DecidableEq m] in
theorem matrix_differentiable
    (h : ∀ i j, DifferentiableAt ℂ (fun z => C z i j) x) :
    DifferentiableAt ℂ C x := by
  let e : (m → m → ℂ) ≃L[ℂ] Sq m := (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
  have d : DifferentiableAt ℂ (fun z i j => C z i j) x :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr (h i)
  exact e.hasFDerivAt.differentiableAt.comp x d

omit [DecidableEq m] in
theorem matrix_entry (h : DifferentiableAt ℂ C x) (i j : m) (v : B) :
    fderiv ℂ C x v i j = fderiv ℂ (fun z => C z i j) x v := by
  let e : Sq m →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  exact (congrArg (fun f : B →L[ℂ] ℂ => f v)
    (e.hasFDerivAt.comp x h.hasFDerivAt).fderiv).symm

theorem ratio (dc : DifferentiableAt ℂ C x) (ds : DifferentiableAt ℂ σ x)
    (hu : IsUnit (C x).det) :
    DifferentiableAt ℂ (fun z => (C z)⁻¹ * σ z) x ∧
    C * (fun z => (C z)⁻¹ * σ z) =ᶠ[𝓝 x] σ := by
  constructor
  · simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (dc.inverse ((Matrix.isUnit_iff_isUnit_det _).mpr hu)).mul ds
  · have h : ContinuousAt (fun y => (C y).det) x :=
      continuous_id.matrix_det.continuousAt.comp dc.continuousAt
    filter_upwards [h.eventually_ne hu.ne_zero] with y hy
    exact Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hy)

variable {ι : Type} {k : Ground} [Algebra.IsAlgebraic ℚ k]
  {a : ι → ℂ}

/-- A chart in ordinary affine coordinates, at a specified tuple.
The last condition is the linearization of the defining ideal. -/
structure Chart (k : Ground) (a : ι → ℂ) (x : B) where
  t : B → ι → ℂ
  value : t x = a
  regular : ∀ i, DifferentiableAt ℂ (fun z => t z i) x
  inj : Function.Injective (fun v i => fderiv ℂ (fun z => t z i) x v)
  tangent : ∀ w, GenericTuple.Tangent k a w ↔
    ∃ v, (fun i => fderiv ℂ (fun z => t z i) x v) = w

namespace Chart
variable (p : Chart k a x)

def coord : B →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi (fun i => (fderiv ℂ (fun z => p.t z i) x).toLinearMap)

def equiv : B ≃ₗ[ℂ] p.coord.range := LinearEquiv.ofInjective p.coord p.inj

def lift : AmbientDer →ₗ[ℂ] B :=
  p.equiv.symm.toLinearMap.comp ((GenericTuple.differential a).codRestrict _
    fun D => (p.tangent _).mp (GenericTuple.from_der a D))

theorem coord_lift (D : AmbientDer) :
    p.coord (p.lift D) = GenericTuple.differential a D :=
  congrArg Subtype.val (p.equiv.apply_symm_apply _)

theorem at_entry (D : AmbientDer) (i : ι) :
    fderiv ℂ (fun z => p.t z i) x (p.lift D) = D (a i) :=
  congrFun (p.coord_lift D) i

theorem onto : Function.Surjective p.lift := by
  intro v
  obtain ⟨D,hD⟩ := GenericTuple.ext_der ((p.tangent (p.coord v)).mpr ⟨v,rfl⟩)
  exact ⟨D,p.inj ((p.coord_lift D).trans (funext hD))⟩

end Chart

variable {F : Ground} {b : ι → F} {P : Sq m}

def tuple (b : ι → F) (P : Sq m) : ι ⊕ (m × m) → ℂ :=
  Sum.elim (fun i => b i) (fun ij => P ij.1 ij.2)

namespace Chart
variable (p : Chart k (tuple b P) x)

def matrix (z : B) : Sq m := Matrix.of (fun i j => p.t z (.inr (i,j)))

omit [Fintype m] [DecidableEq m] [Algebra.IsAlgebraic ℚ k] in
theorem matrix_base : p.matrix x = P := by
  ext i j
  simp [matrix,p.value,tuple]

omit [Algebra.IsAlgebraic ℚ k] [DecidableEq m] in
theorem matrix_regular : DifferentiableAt ℂ p.matrix x :=
  matrix_differentiable (fun i j => p.regular (.inr (i,j)))

omit [DecidableEq m] in
theorem matrix_generic (D : AmbientDer) :
    fderiv ℂ p.matrix x (p.lift D) = δ P D := by
  ext i j
  rw [matrix_entry p.matrix_regular]
  exact p.at_entry D (.inr (i,j))

omit [Fintype m] [DecidableEq m] in
theorem parameter (D : AmbientDer) (i : ι) :
    fderiv ℂ (fun z => p.t z (.inl i)) x (p.lift D) = restrictDer F D (b i) :=
  p.at_entry D (.inl i)

def comparison (a : FlatConnection F m) (hp : IsUnit P.det)
    (C : B → Sq m) (base : C x = P)
    (hc : ∀ i j, DifferentiableAt ℂ (fun z => C z i j) x)
    (gm : ∀ D : AmbientDer, ∀ i j,
      fderiv ℂ (fun z => C z i j) x (p.lift D) = a.differential P (restrictDer F D) i j) :
    Transport.ComparisonChart a P (fun z => (C z)⁻¹ * p.matrix z) x where
  C := C
  σ := p.matrix
  base := base
  value := p.matrix_base
  product := (ratio (matrix_differentiable hc) p.matrix_regular (base.symm ▸ hp)).2
  regular := (ratio (matrix_differentiable hc) p.matrix_regular (base.symm ▸ hp)).1
  dC := fderiv ℂ C x
  dσ := fderiv ℂ p.matrix x
  comparison := (matrix_differentiable hc).hasFDerivAt
  coordinate := p.matrix_regular.hasFDerivAt
  lift := p.lift
  onto := p.onto
  generic := p.matrix_generic
  horizontal := by
    intro D
    ext i j
    rw [matrix_entry (matrix_differentiable hc)]
    exact gm D i j

end Chart
end Periods.Realization.Affine
