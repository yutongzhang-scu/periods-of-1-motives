import Periods.PivotPolynomial
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Selecting the pivot minor in a consistent linear system

First select a spanning family of independent columns. The resulting
matrix has full column rank, so we can select the same number of
independent rows. This works over any field, also at rank zero.
-/
noncomputable section
open Matrix Module
namespace Periods.Packet

variable {K R S : Type} [Field K] [Fintype R] [Fintype S]

theorem independent {V : Type} [AddCommGroup V] [Module K V]
    (v : S → V) (n : ℕ) (hn : finrank K (Submodule.span K (Set.range v)) = n) :
    ∃ c : Fin n → S, Function.Injective c ∧ LinearIndependent K (v ∘ c) ∧
      Submodule.span K (Set.range (v ∘ c)) = Submodule.span K (Set.range v) := by
  obtain ⟨T,c,hc,h,li⟩ := exists_linearIndependent' K v
  let : Fintype T := Fintype.ofInjective c hc
  have e : Fintype.card T = n := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp li, Set.finrank, h,hn]
  let r := (Fintype.equivFinOfCardEq e).symm
  refine ⟨c ∘ r,hc.comp r.injective,li.comp r r.injective,?_⟩
  rw [← Function.comp_assoc, r.surjective.range_comp,h]

structure RankMinor (M : Matrix R S K) where
  rows : Fin M.rank → R
  cols : Fin M.rank → S
  row_inj : Function.Injective rows
  col_inj : Function.Injective cols
  unit : IsUnit (M.submatrix rows cols)
  spans : (M.submatrix id cols).mulVecLin.range = M.mulVecLin.range

namespace RankMinor
variable (M : Matrix R S K)

theorem exists_minor : Nonempty (RankMinor M) := by
  obtain ⟨c,hc,_,span⟩ := independent M.col M.rank M.rank_eq_finrank_span_cols.symm
  let B := M.submatrix id c
  have span' : B.mulVecLin.range = M.mulVecLin.range := by
    rw [range_mulVecLin,range_mulVecLin]
    exact span
  have rank : B.rank = M.rank := by
    change finrank K B.mulVecLin.range = finrank K M.mulVecLin.range
    rw [span']
  obtain ⟨r,hr,li,_⟩ := independent B.row M.rank (B.rank_eq_finrank_span_row.symm.trans rank)
  exact ⟨⟨r,c,hr,hc,Matrix.linearIndependent_rows_iff_isUnit.mp li,span'⟩⟩

def select : RankMinor M := Classical.choice (exists_minor M)

variable {M} (p : RankMinor M)

omit [Fintype R] in
theorem regular : (M.submatrix p.rows p.cols).det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp p.unit).ne_zero

omit [Fintype R] in
theorem complete {b : R → K} (hb : b ∈ M.mulVecLin.range)
    (y : Fin M.rank → K) (h : M.submatrix p.rows p.cols *ᵥ y = b ∘ p.rows) :
    M.submatrix id p.cols *ᵥ y = b := by
  rw [← p.spans] at hb
  obtain ⟨z,rfl⟩ := hb
  have e : y = z := Matrix.mulVec_injective_iff_isUnit.mpr p.unit h
  rw [e]
  rfl

end RankMinor

end Periods.Packet
