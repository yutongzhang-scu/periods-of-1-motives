import Periods.Subquotient
import Periods.Fields

/-!
# The numerical subquotient step in §6

This file contains the part of the main argument that follows once the
differential image inclusion and the tensor-subquotient realization have
been proved.  The inclusion itself is a conclusion of §§2 and 5 of the
paper, so it is deliberately not packaged as certificate data here.
-/

noncomputable section
open Module Cardinal
namespace Periods

variable {m p n k : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype n] [DecidableEq n] [Fintype k]

/-- The §6 numerical conclusion for a specified subquotient, conditional on
the tangent-space inclusion proved in the preceding sections. -/
theorem subquotient_dimension_bound {F : Ground} {P : Sq m}
    (T : Tensor P p) (L : Submodule ℂ (Sq m))
    (S : Subquotient F T L n k) (hp : IsUnit P.det)
    (dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m)
    (hincl : L ≤ LinearMap.range (theta F P dC)) :
    (finrank ℂ S.action.range : Cardinal) ≤
      Algebra.trdeg ℚ (periodField F S.periods) :=
  S.period_bound hp dC hincl

/-- The tensor-subquotient conclusion of §6 with the target Lie algebra
named explicitly. `himage` is the Tannakian identification of the image
of the induced representation with the Lie algebra acting on the quotient.
The proof of the bound itself is internal and reduces to `period_bound`.
-/
theorem tannakian_quotient_dimension_bound {F : Ground} {P : Sq m}
    {T : Tensor P p} {L : Submodule ℂ (Sq m)}
    (S : Subquotient F T L n k) (G : Submodule ℂ (Sq n))
    (himage : S.action.range = G) (hp : IsUnit P.det)
    (dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m)
    (hincl : L ≤ LinearMap.range (theta F P dC)) :
    (finrank ℂ G : Cardinal) ≤
      Algebra.trdeg ℚ (periodField F S.periods) := by
  rw [← himage]
  exact S.period_bound hp dC hincl

omit [DecidableEq m] in
/-- The fixed-algebraic-base specialization.  Its extra lower bound is the
usual comparison-torsor estimate and is exposed separately from the
paper-internal differential argument. -/
theorem equality_over_algebraic_base {F : Ground} [Algebra.IsAlgebraic ℚ F]
    {P : Sq m} (T : Tensor P p) {L : Submodule ℂ (Sq m)}
    (S : Subquotient F T L n k)
    (d : ℕ)
    (hLower : (d : Cardinal) ≤ Algebra.trdeg ℚ (periodField F S.periods))
    (hUpper : Algebra.trdeg F (IntermediateField.adjoin F (entries S.periods)) ≤ d) :
    Algebra.trdeg ℚ (periodField F S.periods) = d :=
  equality_of_torsor F S.periods d hLower hUpper

/-- The coefficient-field reduction in Corollary `allone`. If the
tensor-subquotient and its differential inclusion have been constructed
over the algebraic closure of `F`, the resulting absolute period bound
descends to `F` without changing the finite-dimensional target. -/
theorem tannakian_quotient_bound_over_base {F : Ground} {P : Sq m}
    {T : Tensor P p} {L : Submodule ℂ (Sq m)}
    (S : Subquotient (closedBase F) T L n k)
    (G : Submodule ℂ (Sq n)) (himage : S.action.range = G)
    (hp : IsUnit P.det)
    (dC : Derivation ℚ (closedBase F) ℂ →ₗ[ℂ] Sq m)
    (hincl : L ≤ LinearMap.range (theta (closedBase F) P dC)) :
    (finrank ℂ G : Cardinal) ≤
      Algebra.trdeg ℚ (periodField F S.periods) := by
  rw [← himage]
  exact lower_bound_descends_from_closedBase F S.periods
    (finrank ℂ S.action.range)
    (S.period_bound hp dC hincl)

end Periods

