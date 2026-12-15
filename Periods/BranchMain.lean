import Periods.BranchDiagram
import Periods.ConnectionMain

/-! # From fiberwise comparison to the two conclusions

In the common smooth model it is enough to compare the two arrows
at each embedding of the defining field into the complex numbers.
In particular the Betti matrices supplied at different embeddings can
be unrelated. The field extension, Baire argument, calculation of
velocities, and descent from the surface generator are internal.
-/
noncomputable section
open Module Matrix
open scoped Matrix.Norms.Operator
namespace Periods.Realization
variable {F : Ground} {n : Type} [Fintype n] [DecidableEq n]
  {S : Surfaces F} {N : Object n} {q : Locus F N}

namespace Surfaces

structure FiberwisePair (S : Surfaces F) (q : Locus F N) extends S.Generates N where
  A : Type
  [ring : CommRing A]
  [domain : IsDomain A]
  [count : Countable A]
  [alg : Algebra A F]
  K : Type
  [field : Field K]
  [fieldAlg : Algebra A K]
  [frac : IsFractionRing A K]
  [overK : Algebra K F]
  [tower : IsScalarTower A K F]
  [ext : Algebra.IsAlgebraic K F]
  k : Ground
  [baseAlg : Algebra.IsAlgebraic ℚ k]
  B : Type
  [norm : NormedAddCommGroup B]
  [space : NormedSpace ℂ B]
  [baire : BaireSpace B]
  x : B
  U : Set B
  model : Branch.Model F A x U
  smooth : Branch.Smooth model k
  triple : Branch.Triple smooth maps (S.locus i).change q.change

attribute [instance] FiberwisePair.ring FiberwisePair.domain FiberwisePair.count
  FiberwisePair.alg FiberwisePair.field FiberwisePair.fieldAlg FiberwisePair.frac
  FiberwisePair.overK FiberwisePair.tower FiberwisePair.ext FiberwisePair.baseAlg
  FiberwisePair.norm FiberwisePair.space FiberwisePair.baire

def FiberwisePair.spreadPair (t : S.FiberwisePair q) : S.SpreadPair q where
  toGenerates := t.toGenerates
  middle := t.triple.middleForm
  germs := t.triple.germ t.K

theorem FiberwisePair.inclusion (t : S.FiberwisePair q) (inc : S.Pointwise) :
    tangent N.MT ≤ q.directions :=
  t.spreadPair.compatible.differential inc

end Surfaces

namespace Paper
variable {R : Realizations F}

theorem via_fibers (andre : R.Andre) (tann : R.Tannakian)
    (q : FinTrdeg ℚ F → Charts R) (surfaces : FinTrdeg ℚ F → Surfaces F)
    (pairs : ∀ h i, Nonempty ((surfaces h).FiberwisePair (q h i)))
    (inc : ∀ h, (surfaces h).Pointwise) :
    Prediction R ∧ ∀ h, DifferentialConclusion R (q h) :=
  main andre tann q surfaces (fun h i => (pairs h i).map Surfaces.FiberwisePair.spreadPair) inc

theorem fiberwise_allone (F : Ground) {R : Realizations (closedBase F)}
    (andre : R.Andre) (tann : R.Tannakian)
    (q : FinTrdeg ℚ (closedBase F) → Charts R)
    (surfaces : FinTrdeg ℚ (closedBase F) → Surfaces (closedBase F))
    (pairs : ∀ h i, Nonempty ((surfaces h).FiberwisePair (q h i)))
    (inc : ∀ h, (surfaces h).Pointwise) (N : R.Objects) :
    (dimension (R.obj N).MT : Cardinal) ≤ Algebra.trdeg ℚ (periodField F (R.obj N).comparison) :=
  lower_bound_descends_from_closedBase F _ _ ((via_fibers andre tann q surfaces pairs inc).1 N).1

end Paper
end Periods.Realization
