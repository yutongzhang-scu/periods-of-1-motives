import Periods.RankMinor

/-! # Pivot selection for the affine equations in the last block

The test map is linear on all endomorphisms. Its target is the list of
scalar equations. Only a spanning family is required for the possible
unknowns, with no direct-sum assumption on the two Lie subspaces.
-/
noncomputable section
open Module Matrix
namespace Periods.Packet
variable {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "EndV" => Module.End ℂ V

structure System (s : LastBlock.Setup V) (F : Submodule ℂ V) where
  R : Type
  [rows : Fintype R]
  S : Type
  [cols : Fintype S]
  gen : S → EndV
  spanning : Submodule.span ℂ (Set.range gen) = s.J ⊔ s.d
  test : EndV →ₗ[ℂ] (R → ℂ)
  b : R → ℂ
  describes : ∀ X, test X = b ↔ (∀ v ∈ F, X v = 0) ∧ ∀ v, X v + v ∈ F

attribute [instance] System.rows System.cols
namespace System
variable {s : LastBlock.Setup V} {F : Submodule ℂ V} (p : System s F)

def matrix : Matrix p.R p.S ℂ := of fun i j => p.test (p.gen j) i

theorem applied {I : Type} [Fintype I] (c : I → p.S) (y : I → ℂ) :
    p.test (Fintype.linearCombination ℂ (p.gen ∘ c) y) = (p.matrix.submatrix id c) *ᵥ y := by
  funext i
  simp [Fintype.linearCombination_apply,map_sum,Finset.sum_apply,Matrix.mulVec,dotProduct,
    matrix,mul_comm]

theorem consistent (e : ∃ X, s.Solves F X) : p.b ∈ p.matrix.mulVecLin.range := by
  obtain ⟨X,hx,he⟩ := e
  rw [← p.spanning,← Fintype.range_linearCombination] at hx
  obtain ⟨y,rfl⟩ := hx
  refine ⟨y,?_⟩
  exact (p.applied id y).symm.trans ((p.describes _).mpr he)

/-- Set all nonpivot variables to zero. -/
def embed (a : RankMinor p.matrix) : (Fin p.matrix.rank → ℂ) →ₗ[ℂ] EndV :=
  Fintype.linearCombination ℂ (p.gen ∘ a.cols)

theorem column (a : RankMinor p.matrix) (i : Fin p.matrix.rank) :
    p.embed a (Pi.basisFun ℂ _ i) = p.gen (a.cols i) := by
  simp [embed,Fintype.linearCombination_apply,Pi.basisFun_apply,Pi.single_apply]

def pivotAt (e : ∃ X, s.Solves F X) (a : RankMinor p.matrix) : Pivot s F where
  r := p.matrix.rank
  A := p.matrix.submatrix a.rows a.cols
  b := p.b ∘ a.rows
  embed := p.embed a
  regular := a.regular
  equations y h := by
    constructor
    · rw [← p.spanning,embed,Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self (a.cols j)))
    · apply (p.describes _).mp
      rw [embed,p.applied]
      exact a.complete (p.consistent e) y h

def pivot (e : ∃ X, s.Solves F X) := p.pivotAt e (RankMinor.select p.matrix)

theorem size (e : ∃ X, s.Solves F X) :
    (p.pivot e).r ≤ Fintype.card p.S ∧ (p.pivot e).r ≤ Fintype.card p.R :=
  ⟨p.matrix.rank_le_card_width,p.matrix.rank_le_card_height⟩

theorem selected_entries (e : ∃ X, s.Solves F X) {H : ℝ}
    (h : ∀ i j, ‖p.matrix i j‖ ≤ H) : ∀ i j, ‖(p.pivot e).A i j‖ ≤ H :=
  fun i j => h ((RankMinor.select p.matrix).rows i) ((RankMinor.select p.matrix).cols j)

end System
end Periods.Packet
