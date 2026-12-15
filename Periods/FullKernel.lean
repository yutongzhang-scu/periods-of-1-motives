import Periods.RealizedMain

/-! # The example following Corollary 6.1

The full weight-lowering hypothesis identifies the kernel with the
three off-diagonal blocks. The rank of the graded quotient is the
usual dimension of the symplectic similitude group. -/
noncomputable section
open Module
namespace Periods.Realization

abbrev LowerBlocks (g r s : ℕ) :=
  Matrix (Fin (2*g)) (Fin r) ℂ × Matrix (Fin s) (Fin (2*g)) ℂ ×
    Matrix (Fin s) (Fin r) ℂ

theorem block_rank (g r s : ℕ) :
    finrank ℂ (LowerBlocks g r s) = 2*g*(r+s) + r*s := by
  simp only [LowerBlocks,finrank_prod,finrank_matrix,Fintype.card_fin,finrank_self,mul_one]
  ring

def fullDimension (g r s : ℕ) := 2*g^2 + g + 1 + 2*g*(r+s) + r*s

variable {m : Type} [Fintype m] [DecidableEq m] {g r s : ℕ}
    {G : Type} [AddCommGroup G] [Module ℂ G]
    {H : Subgroup (End ℂ (m → ℂ))ˣ}

/-- Differentiated exact sequence for the full unitriangular kernel. -/
structure FullKernel (H : Subgroup (End ℂ (m → ℂ))ˣ)
    (G : Type) [AddCommGroup G] [Module ℂ G] (g r s : ℕ) where
  lower : LowerBlocks g r s →ₗ[ℂ] tangent H
  graded : tangent H →ₗ[ℂ] G
  injective : Function.Injective lower
  surjective : Function.Surjective graded
  exactSeq : Function.Exact lower graded

theorem FullKernel.dimension_eq (p : FullKernel H G g r s)
    (similitudes : finrank ℂ G = 2*g^2 + g + 1) : dimension H = fullDimension g r s := by
  have h := p.graded.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr p.surjective,finrank_top,
    LinearMap.exact_iff.mp p.exactSeq,LinearMap.finrank_range_of_inj p.injective,
    block_rank,similitudes] at h
  unfold dimension fullDimension
  rw [← h]
  omega

theorem Realizations.example_bound {F : Ground} (R : Realizations F)
    (andre : R.Andre) (tann : R.Tannakian) (loc : R.LocalTheory) (N : R.Objects)
    (p : FullKernel (R.obj N).MT G g r s) (similitudes : finrank ℂ G = 2*g^2 + g + 1) :
    (fullDimension g r s : Cardinal) ≤ Algebra.trdeg ℚ (periodField F (R.obj N).comparison) := by
  rw [← p.dimension_eq similitudes]
  exact (R.main andre tann loc N).1

theorem genus_two : fullDimension 2 1 1 = 20 := by decide

theorem Realizations.genus_two_bound {F : Ground} (R : Realizations F)
    (andre : R.Andre) (tann : R.Tannakian) (loc : R.LocalTheory) (N : R.Objects)
    (p : FullKernel (R.obj N).MT G 2 1 1) (similitudes : finrank ℂ G = 11) :
    20 ≤ Algebra.trdeg ℚ (periodField F (R.obj N).comparison) := by
  simpa only [genus_two,Nat.cast_ofNat] using R.example_bound andre tann loc N p similitudes

end Periods.Realization
