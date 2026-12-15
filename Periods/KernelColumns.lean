import Periods.RankMinor
import Periods.PacketBounds

/-! # Integer kernel generators by complementary minors, §2

For each column, solve for it using the selected columns and clear the
same determinant. Subtract this linear combination from the column's
unit vector. The vectors so obtained span the entire kernel, including
for a rank-zero matrix.
-/
noncomputable section
open Module Matrix
namespace Periods.Orbit
variable {R S : Type} [Fintype R] [Fintype S] [DecidableEq S]
    {K : Type} [Field K] {M : Matrix R S K}
open Packet

def extend (c : Fin M.rank → S) : (Fin M.rank → K) →ₗ[K] (S → K) :=
  Fintype.linearCombination K (fun i => Pi.single (c i) 1)

omit [Fintype R] in
theorem extend_apply (c : Fin M.rank → S) (x : Fin M.rank → K) :
    M *ᵥ extend (M := M) c x = M.submatrix id c *ᵥ x := by
  change M.mulVecLin (extend (M := M) c x) = _
  rw [extend,Fintype.linearCombination_apply,map_sum]
  funext i
  simp [Finset.sum_apply,Matrix.mulVec,dotProduct,mul_comm]

def solution (p : RankMinor M) := (M.submatrix p.rows p.cols).cramer

def generator (p : RankMinor M) (s : S) : S → K :=
  (M.submatrix p.rows p.cols).det • Pi.single s 1 -
    extend (M := M) p.cols (solution p (M.col s ∘ p.rows))

omit [Fintype R] in
theorem solves (p : RankMinor M) (s : S) : generator p s ∈ M.mulVecLin.ker := by
  rw [LinearMap.mem_ker,generator,map_sub,map_smul,Matrix.mulVecLin_apply,
    Matrix.mulVecLin_apply,extend_apply,sub_eq_zero]
  have h : M *ᵥ Pi.single s 1 = M.col s := by simp
  rw [h]
  symm
  apply p.complete
  · exact Submodule.smul_mem _ _ (show M.col s ∈ M.mulVecLin.range from ⟨_,h⟩)
  · rw [solution,mulVec_cramer]
    rfl

theorem sum_single (x : S → K) : ∑ s, x s • Pi.single s 1 = x := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

omit [Fintype R] in
theorem spans (p : RankMinor M) : Submodule.span K (Set.range (generator p)) = M.mulVecLin.ker := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact solves p s
  intro x hx
  have hm : ∑ s, x s • generator p s ∈ Submodule.span K (Set.range (generator p)) :=
    Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
  have hz : ∑ s, x s • (M.col s ∘ p.rows) = 0 := by
    funext i
    have e := congrFun (LinearMap.mem_ker.mp hx) (p.rows i)
    simpa [Finset.sum_apply,Matrix.mulVec,dotProduct,mul_comm] using e
  have eq : ∑ s, x s • generator p s = (M.submatrix p.rows p.cols).det • x := by
    unfold generator
    simp only [smul_sub,Finset.sum_sub_distrib,← map_smul,← map_sum,hz,map_zero,sub_zero]
    conv_rhs => rw [← sum_single x,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [smul_comm]
  rw [eq] at hm
  exact (Submodule.smul_mem_iff _ p.regular).mp hm

end Periods.Orbit
