import Periods.MaurerCartan
import Periods.Subquotient

/-! # Pullback of a flat connection in period coordinates

We use the convention ∇ = d + A. In a horizontal frame C one has dC = -AC.
The form on the varied frame P is P⁻¹(dP + AP). Only curvature zero in the
original coordinates is needed for the Maurer–Cartan calculation.
-/
noncomputable section
open Matrix
namespace Periods

variable {m : Type} [Fintype m] [DecidableEq m] {F : Ground}

/-- The matrix of the connection on the parameter field. The flatness
condition is evaluated after extension to ambient derivations. -/
structure FlatConnection (F : Ground) (m : Type) [Fintype m] [DecidableEq m] where
  A : Derivation ℚ F ℂ →ₗ[ℂ] Sq m
  flat : ∀ D E : AmbientDer,
    A (restrictDer F ⁅D,E⁆) =
      dmat D (A (restrictDer F E)) - dmat E (A (restrictDer F D)) +
      A (restrictDer F D) * A (restrictDer F E) -
      A (restrictDer F E) * A (restrictDer F D)

namespace FlatConnection
variable (a : FlatConnection F m) (P : Sq m)

def differential : Derivation ℚ F ℂ →ₗ[ℂ] Sq m :=
  -((LinearMap.mulRight ℂ P).comp a.A)

theorem horizontal (D : Derivation ℚ F ℂ) :
    a.differential P D = -(a.A D * P) := rfl

theorem gauge (hp : IsUnit P.det) (D : AmbientDer) :
    dmat D P = P * theta F P (a.differential P) D - a.A (restrictDer F D) * P := by
  change dmat D P = P * (P⁻¹ * (dmat D P - (-(a.A (restrictDer F D) * P)))) - _
  rw [Matrix.mul_nonsing_inv_cancel_left P _ hp, sub_neg_eq_add, add_sub_cancel_right]

theorem equation (hp : IsUnit P.det) (D E : AmbientDer) :
    let t := theta F P (a.differential P)
    t ⁅D,E⁆ = dmat D (t E) - dmat E (t D) + t D * t E - t E * t D := by
  let t := theta F P (a.differential P)
  let b := a.A.comp (restrictDer F)
  have d (X : AmbientDer) : dmat X P = P * t X - b X * P := a.gauge P hp X
  have h : b ⁅D,E⁆ = dmat D (b E) - dmat E (b D) + b D * b E - b E * b D :=
    a.flat D E
  have ds (X : AmbientDer) (R S : Sq m) :
      dmat X (R-S) = dmat X R - dmat X S := by
    ext i j
    simp [dmat]
  have step := dmat_lie D E P
  rw [d ⁅D,E⁆, h, d E, d D, ds, ds, dmat_mul, dmat_mul, dmat_mul, dmat_mul,
    d D, d E] at step
  have left : P * t ⁅D,E⁆ = P * (dmat D (t E) - dmat E (t D) + t D * t E - t E * t D) := by
    rw [sub_eq_iff_eq_add.mp step]
    noncomm_ring
  exact (Matrix.nonsing_inv_mul_cancel_left P _ hp).symm.trans
    ((congrArg (P⁻¹ * ·) left).trans (Matrix.nonsing_inv_mul_cancel_left P _ hp))

def form (hp : IsUnit P.det) : MaurerCartanForm ℚ ℂ m :=
  ⟨theta F P (a.differential P), a.equation P hp⟩

end FlatConnection
end Periods
