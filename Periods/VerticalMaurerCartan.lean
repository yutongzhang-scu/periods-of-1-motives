import Periods.Subquotient
import Periods.MaurerCartan

/-!
# Vertical Maurer--Cartan closure

For derivations that kill the parameter field, the comparison differential
reduces to the logarithmic differential of the period matrix.  If the values
of that logarithmic differential are defined over the parameter field, the
Maurer--Cartan equation makes its image closed under commutators.
-/

noncomputable section
open Matrix
namespace Periods

/-- A derivation of `ℂ` which vanishes on `F`, viewed as an `F`-derivation. -/
def verticalLift (F : Ground) (D : AmbientDer)
    (hD : restrictDer F D = 0) : Derivation F ℂ ℂ :=
  overConstants D F (fun a => restrictDer_zero hD a.property)

/-- The commutator of derivations vanishing on `F` also vanishes on `F`. -/
theorem restrictDer_commutator_eq_zero (F : Ground) (D E : AmbientDer)
    (hD : restrictDer F D = 0) (hE : restrictDer F E = 0) :
    restrictDer F ⁅D, E⁆ = 0 := by
  apply Derivation.ext
  intro a
  have hd : D (a : ℂ) = 0 := restrictDer_zero hD a.property
  have he : E (a : ℂ) = 0 := restrictDer_zero hE a.property
  change D (E (a : ℂ)) - E (D (a : ℂ)) = 0
  rw [he, hd, D.map_zero, E.map_zero]
  simp

/-- Lifting a commutator agrees with taking the commutator after lifting. -/
theorem verticalLift_commutator (F : Ground) (D E : AmbientDer)
    (hD : restrictDer F D = 0) (hE : restrictDer F E = 0)
    (hDE : restrictDer F ⁅D, E⁆ = 0) :
    verticalLift F ⁅D, E⁆ hDE = ⁅verticalLift F D hD, verticalLift F E hE⁆ := by
  apply Derivation.ext
  intro a
  rfl

private theorem theta_eq_frameMaurerCartan {m : Type} [Fintype m] [DecidableEq m]
    (F : Ground) (P : Sq m) (hP : IsUnit P.det)
    (dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m)
    (D : AmbientDer) (hD : restrictDer F D = 0) :
    theta F P dC D = frameMaurerCartan P (verticalLift F D hD) := by
  have hvertical := theta_vertical hP dC hD
  have h : frameMaurerCartan P (verticalLift F D hD) = theta F P dC D := by
    change P⁻¹ * δ P D = theta F P dC D
    calc
      P⁻¹ * δ P D = P⁻¹ * (P * theta F P dC D) := by rw [hvertical]
      _ = theta F P dC D := Matrix.nonsing_inv_mul_cancel_left P _ hP
  exact h.symm

/-- If two vertical tangent directions give matrices over `F`, their
commutator direction gives the commutator matrix. This is the Lie-closure
step for the constant part of the vertical differential image. -/
theorem theta_commutator_of_vertical_defined {m : Type} [Fintype m] [DecidableEq m]
    (F : Ground) (P : Sq m) (hP : IsUnit P.det)
    (dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m) (D E : AmbientDer)
    (hD : restrictDer F D = 0) (hE : restrictDer F E = 0)
    (hθD : DefinedOver F (theta F P dC D))
    (hθE : DefinedOver F (theta F P dC E)) :
    theta F P dC ⁅D, E⁆ =
      theta F P dC D * theta F P dC E - theta F P dC E * theta F P dC D := by
  let hDE := restrictDer_commutator_eq_zero F D E hD hE
  let D' := verticalLift F D hD
  let E' := verticalLift F E hE
  have hD0 : dmat D' (theta F P dC E) = 0 := by
    change δ (theta F P dC E) D = 0
    exact δ_of_definedOver hθE hD
  have hE0 : dmat E' (theta F P dC D) = 0 := by
    change δ (theta F P dC D) E = 0
    exact δ_of_definedOver hθD hE
  calc
    theta F P dC ⁅D, E⁆ =
        frameMaurerCartan P (verticalLift F ⁅D, E⁆ hDE) :=
          theta_eq_frameMaurerCartan F P hP dC ⁅D, E⁆ hDE
    _ = frameMaurerCartan P ⁅D', E'⁆ := by
          rw [verticalLift_commutator]
    _ = dmat D' (frameMaurerCartan P E') -
          dmat E' (frameMaurerCartan P D') +
          frameMaurerCartan P D' * frameMaurerCartan P E' -
            frameMaurerCartan P E' * frameMaurerCartan P D' :=
          frameMaurerCartan_equation P hP D' E'
    _ = theta F P dC D * theta F P dC E -
          theta F P dC E * theta F P dC D := by
          rw [← theta_eq_frameMaurerCartan F P hP dC E hE,
            ← theta_eq_frameMaurerCartan F P hP dC D hD, hD0, hE0]
          simp

end Periods
