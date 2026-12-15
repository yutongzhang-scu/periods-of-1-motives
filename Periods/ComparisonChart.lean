import Periods.FlatComparison
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Comparison in a smooth local chart

The lift from ambient derivations to the tangent coordinates is kept
explicit. Its surjectivity is the generic-point condition. -/
noncomputable section
open Filter Topology Matrix
open scoped Matrix.Norms.Operator
namespace Periods.Transport

variable {m : Type} [Fintype m] [DecidableEq m]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Φ : B → Sq m} {x : B} {F : Ground} {P : Sq m}

/-- Coordinate data before differentiating CΦ = σ. -/
structure ComparisonChart (a : FlatConnection F m) (P : Sq m) (Φ : B → Sq m) (x : B) where
  C : B → Sq m
  σ : B → Sq m
  base : C x = P
  value : σ x = P
  product : C * Φ =ᶠ[𝓝 x] σ
  regular : DifferentiableAt ℂ Φ x
  dC : B →L[ℂ] Sq m
  dσ : B →L[ℂ] Sq m
  comparison : HasFDerivAt C dC x
  coordinate : HasFDerivAt σ dσ x
  lift : AmbientDer →ₗ[ℂ] B
  onto : Function.Surjective lift
  horizontal : ∀ D, dC (lift D) = a.differential P (restrictDer F D)
  generic : ∀ D, dσ (lift D) = δ P D

namespace ComparisonChart
variable {a : FlatConnection F m} (c : ComparisonChart a P Φ x)
include c

theorem identity (hp : IsUnit P.det) : Φ x = 1 := by
  have h : c.C x * Φ x = c.σ x := c.product.eq_of_nhds
  rw [c.base, c.value] at h
  exact (Matrix.nonsing_inv_mul_cancel_left P (Φ x) hp).symm.trans
    ((congrArg (P⁻¹ * ·) h).trans (Matrix.nonsing_inv_mul P hp))

theorem derivative (hp : IsUnit P.det) (D : AmbientDer) :
    fderiv ℂ Φ x (c.lift D) = theta F P (a.differential P) D := by
  have e := (c.comparison.mul' c.regular.hasFDerivAt).unique
    (c.coordinate.congr_of_eventuallyEq c.product)
  have h : c.C x * (fderiv ℂ Φ x (c.lift D)) + c.dC (c.lift D) * Φ x =
      c.dσ (c.lift D) := DFunLike.congr_fun e (c.lift D)
  rw [c.base, c.identity hp, Matrix.mul_one, c.generic, c.horizontal] at h
  change _ = P⁻¹ * (δ P D - a.differential P (restrictDer F D))
  rw [← h, add_sub_cancel_right, Matrix.nonsing_inv_mul_cancel_left P _ hp]

theorem tangent (hp : IsUnit P.det) :
    (fderiv ℂ Φ x).toLinearMap.range = (a.form P hp).form.range := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    obtain ⟨D, rfl⟩ := c.onto v
    exact ⟨D, (c.derivative hp D).symm⟩
  · rintro _ ⟨D, rfl⟩
    exact ⟨c.lift D, c.derivative hp D⟩

end ComparisonChart
end Periods.Transport
