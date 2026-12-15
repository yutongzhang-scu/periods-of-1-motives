import Periods.PacketRecovery
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Polynomial specialization of the cleared Cramer numerator

The entries of the square minor and right side lie in a polynomial
ring. Expansion is taken before evaluation, including for the empty minor.
-/
noncomputable section
open Module Matrix Real
namespace Periods.Packet

/-- The factorial bound is uniform over all pivot patterns. -/
theorem minor_bound {n : ℕ} {R : ℝ} (hr : 0 ≤ R) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, ‖M i j‖ ≤ R) :
    ‖M.det‖ ≤ (n.factorial : ℝ) * R^n := by
  induction n with
  | zero => simp [Matrix.det_isEmpty]
  | succ n ih =>
    rw [Matrix.det_succ_row M 0]
    apply (norm_sum_le_of_le _ (n := fun _ => R * ((n.factorial : ℝ) * R^n)) ?_).trans
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.factorial_succ, Nat.cast_mul, pow_succ]
      exact le_of_eq (by ring)
    intro j _
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_mul (h _ _) (ih _ (fun _ _ => h _ _)) (norm_nonneg _) hr

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {s : LastBlock.Setup V} {F : Submodule ℂ V}

/-- Coefficients in a common field, evaluated at one point of the sheet.
The functional is recorded on the pivot columns. -/
structure PolynomialPivot (p : Pivot s F) (ell : Module.Dual ℂ (Module.End ℂ V))
    (R : Type) [Field R] (d : ℕ) (ev : MvPolynomial (Fin d) R →+* ℂ) where
  A : Matrix (Fin p.r) (Fin p.r) (MvPolynomial (Fin d) R)
  b : Fin p.r → MvPolynomial (Fin d) R
  w : Fin p.r → MvPolynomial (Fin d) R
  matrix : ∀ i j, ev (A i j) = p.A i j
  rhs : ∀ i, ev (b i) = p.b i
  coeff : ∀ i, ev (w i) = ell (p.embed (Pi.basisFun ℂ (Fin p.r) i))

namespace PolynomialPivot
variable {p : Pivot s F} {ell : Module.Dual ℂ (Module.End ℂ V)} {R : Type} [Field R] {d : ℕ}
    {ev : MvPolynomial (Fin d) R →+* ℂ} (a : PolynomialPivot p ell R d ev)

def numerator := ∑ i, (a.A.updateCol i a.b).det * a.w i

theorem eval_det : ev a.A.det = p.A.det := by
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => a.matrix i j)

theorem eval_minor (i : Fin p.r) :
    ev (a.A.updateCol i a.b).det = p.A.cramer p.b i := by
  rw [RingHom.map_det, cramer_apply]
  congr 1
  ext k l
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, updateCol_apply]
  split <;> [exact a.rhs k; exact a.matrix k l]

theorem eval_numerator : ev a.numerator = p.numerator ell := by
  have h := (Pi.basisFun ℂ (Fin p.r)).sum_repr (p.A.cramer p.b)
  rw [Pivot.numerator, ← h]
  simp only [numerator, map_sum, map_mul, a.eval_minor, a.coeff, map_smul,
    Pi.basisFun_repr, smul_eq_mul]

end PolynomialPivot
end Periods.Packet
