import Periods.LinearEquations
import Periods.PolynomialGap

/-! # Polynomial data before pivot selection

All entries refer to the full rectangular system. Extraction of the
minor and the functionals on its selected columns uses the same indices
as the linear-algebra construction. The consistency proof has no role
in choosing a polynomial.
-/
noncomputable section
open Module Matrix
namespace Periods.Packet
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {s : LastBlock.Setup V} {F : Submodule ℂ V}
  {R : Type} [Field R] {d : ℕ}

structure PolynomialSystem (p : System s F) (ell : Dual ℂ (End ℂ V))
    (R : Type) [Field R] (d : ℕ) (ev : MvPolynomial (Fin d) R →+* ℂ) where
  A : Matrix p.R p.S (MvPolynomial (Fin d) R)
  b : p.R → MvPolynomial (Fin d) R
  w : p.S → MvPolynomial (Fin d) R
  matrix : ∀ i j, ev (A i j) = p.matrix i j
  rhs : ∀ i, ev (b i) = p.b i
  coeff : ∀ i, ev (w i) = ell (p.gen i)

namespace PolynomialSystem
variable {p : System s F} {ell : Dual ℂ (End ℂ V)} {ev : MvPolynomial (Fin d) R →+* ℂ}
    (a : PolynomialSystem p ell R d ev)

def minor (r : RankMinor p.matrix) (e : ∃ X, s.Solves F X) :
    PolynomialPivot (p.pivotAt e r) ell R d ev where
  A := a.A.submatrix r.rows r.cols
  b := a.b ∘ r.rows
  w := a.w ∘ r.cols
  matrix i j := a.matrix (r.rows i) (r.cols j)
  rhs i := a.rhs (r.rows i)
  coeff i := (a.coeff (r.cols i)).trans (congrArg ell (p.column r i).symm)

def numerator (r : RankMinor p.matrix) :=
  ∑ i, ((a.A.submatrix r.rows r.cols).updateCol i (a.b ∘ r.rows)).det * a.w (r.cols i)

theorem same (r : RankMinor p.matrix) (e : ∃ X, s.Solves F X) :
    (a.minor r e).numerator = a.numerator r := rfl

end PolynomialSystem
end Periods.Packet
