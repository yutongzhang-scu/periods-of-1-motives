import Periods.BranchFields

/-! # Ambient derivations on an affine analytic chart

Local compatibility of algebraic and analytic tangents is used only
for the smooth coordinate chart itself. The lift of a derivation,
its surjectivity and the derivatives of all regular coordinates
follow from this identification.
-/
noncomputable section
open Filter Topology Matrix
namespace Periods.Realization.Branch
variable {A B : Type} [CommRing A] [IsDomain A] {F : Ground}
  [Algebra A F] [NormedAddCommGroup B] [NormedSpace ℂ B]
  {U : Set B} {x : B} {m n : Type}

def line (x v : B) (z : ℂ) := x + z • v

@[simp] theorem line_zero (x v : B) : line x v 0 = x := by simp [line]

theorem line_deriv (x v : B) : HasDerivAt (line x v) v 0 := by
  unfold line
  have h := (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x)
  rw [one_smul] at h
  exact h

theorem line_tendsto (x v : B) : Tendsto (line x v) (𝓝 0) (𝓝 x) := by
  simpa using (line_deriv x v).continuousAt.tendsto

/-- Velocity of a holomorphic matrix along a line in a fixed chart. -/
theorem line_velocity {f : B → Matrix m n ℂ} {d : Matrix m n ℂ}
    (h : Hol U f) (hx : x ∈ U) (v : B)
    (a : ∀ i j, fderiv ℂ (fun z => f z i j) x v = d i j) :
    Velocity (f ∘ line x v) d := by
  intro i j
  have t : HasFDerivAt (fun z => f z i j) (fderiv ℂ (fun z => f z i j) x) (line x v 0) := by
    rw [line_zero]
    exact (h i j x hx).differentiableAt.hasFDerivAt
  rw [← a]
  exact t.comp_hasDerivAt _ (line_deriv x v)

/-- Smooth coordinates identify the tangent space with the solutions of
the linearized polynomial relations in the affine coordinate ring.
Here the tuple ranges over all regular functions on the fixed open. -/
structure Smooth (p : Model F A x U) (k : Ground) where
  coordinates : B →ₗ[ℂ] (A → ℂ)
  entries : ∀ v a, coordinates v a =
    fderiv ℂ (fun z => p.atPoint z a) x v
  injective : Function.Injective coordinates
  exact : ∀ v, v ∈ coordinates.range ↔ GenericTuple.Tangent k (p.atPoint x) v

namespace Smooth
variable {p : Model F A x U} {k : Ground} [Algebra.IsAlgebraic ℚ k]
    (s : Smooth p k)

def value : AmbientDer →ₗ[ℂ] s.coordinates.range :=
  (GenericTuple.differential (p.atPoint x)).codRestrict _ (fun D =>
    (s.exact _).mpr (GenericTuple.from_der _ D))

def equiv : B ≃ₗ[ℂ] s.coordinates.range := LinearEquiv.ofInjective _ s.injective

def lift : AmbientDer →ₗ[ℂ] B := s.equiv.symm.toLinearMap.comp s.value

theorem lift_spec (D : AmbientDer) :
    s.coordinates (s.lift D) = GenericTuple.differential (p.atPoint x) D :=
  congrArg Subtype.val (s.equiv.apply_symm_apply (s.value D))

theorem onto : Function.Surjective s.lift := by
  intro v
  obtain ⟨D,hD⟩ := GenericTuple.ext_der ((s.exact _).mp
    (LinearMap.mem_range_self s.coordinates v))
  exact ⟨D,s.injective ((s.lift_spec D).trans (funext hD))⟩

theorem entry (D : AmbientDer) (a : A) :
    fderiv ℂ (fun z => p.atPoint z a) x (s.lift D) = D (algebraMap A F a : ℂ) := by
  rw [← s.entries,s.lift_spec]
  change D (p.atPoint x a) = _
  rw [p.base]

theorem regular (D : AmbientDer) (t : Matrix m n A) :
    Velocity (p.specialize t ∘ line x (s.lift D)) (δ (deRham (t.map (algebraMap A F))) D) :=
  line_velocity (p.hol t) p.mem _ (fun i j => s.entry D (t i j))

end Smooth
end Periods.Realization.Branch
