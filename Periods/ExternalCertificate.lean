import Periods.MainTheorem

/-!
# External certificate interface

The analytic and arithmetic part of the paper produces, for a chosen tensor
subquotient, an inclusion of its Lie space in the image of the differential of
the comparison map.  This file gives that conclusion a small, explicit input
interface.  It is useful when the published results (A1)--(A3), or an
independent formalization of the §§2--5 argument, are supplied outside this
repository.

No project axiom is introduced here.  A certificate is an ordinary Lean
structure whose fields must be provided by the caller.  The theorem below is
the fully formalized numerical consequence of such a certificate.
-/

noncomputable section
open Module Cardinal
namespace Periods

variable {m p n k : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype n] [DecidableEq n] [Fintype k]

/-- Data exported by the comparison/packet argument for one tensor
subquotient.  The field `differential_inclusion` is the exact point at which
the paper's §§2--5 input enters the §6 period estimate. -/
structure ExternalPeriodCertificate (F : Ground) (P : Sq m) where
  T : Tensor P p
  L : Submodule ℂ (Sq m)
  S : Subquotient F T L n k
  hp : IsUnit P.det
  dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m
  differential_inclusion : L ≤ LinearMap.range (theta F P dC)

/-- The period inequality for the image of the quotient representation,
obtained solely from the certificate and the proved differential/field
theory library. -/
theorem ExternalPeriodCertificate.period_bound
    {F : Ground} {P : Sq m} (C : ExternalPeriodCertificate (m := m) (p := p)
      (n := n) (k := k) F P) :
    (finrank ℂ C.S.action.range : Cardinal) ≤
      Algebra.trdeg ℚ (periodField F C.S.periods) := by
  exact C.S.period_bound C.hp C.dC C.differential_inclusion

/-- The same conclusion after identifying the image with an externally
specified target Lie algebra. -/
theorem ExternalPeriodCertificate.target_bound
    {F : Ground} {P : Sq m} (C : ExternalPeriodCertificate (m := m) (p := p)
      (n := n) (k := k) F P) (G : Submodule ℂ (Sq n))
    (himage : C.S.action.range = G) :
    (finrank ℂ G : Cardinal) ≤
      Algebra.trdeg ℚ (periodField F C.S.periods) := by
  rw [← himage]
  exact C.period_bound

end Periods
