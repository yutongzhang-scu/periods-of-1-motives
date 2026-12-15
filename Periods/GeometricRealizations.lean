import Periods.RationalFrames
import Periods.CurveSystems

/-! # Exact realizations of a geometric subquotient

All matrices use the same de Rham bases over the ground field.
At a different embedding into the complex numbers only a single
Betti basis is selected. Its choice has no analytic significance.
-/
noncomputable section
open Matrix
namespace Periods.Realization.Geometric
open Periods.Realization.Affine

structure Framed (F : Ground) where
  index : Type
  [finite : Fintype index]
  [decide : DecidableEq index]
  obj : Object index
  comparisonAt : (F →+* ℂ) → Sq index
  base : comparisonAt (algebraMap F ℂ) = obj.comparison
  iso : ∀ e, IsUnit (comparisonAt e).det

attribute [instance] Framed.finite Framed.decide

variable {F : Ground}

namespace Framed
variable (M : Framed F)

def fiber : Fibers F M.index := fun e => {A | Rebase (M.comparisonAt e) A}

theorem base_mem : M.obj.comparison ∈ M.fiber (algebraMap F ℂ) := by
  change Rebase _ _
  rw [M.base]

abbrev Marking := Marked F M.obj.comparison M.fiber

def Lower : Prop := (dimension M.obj.MT : Cardinal) ≤
    Algebra.trdeg ℚ (periodField F M.obj.comparison)

def Prediction : Prop := M.Lower ∧ dimension M.obj.MT = dimension M.obj.Gal

def Inclusion (C : M.Marking) : Prop := tangent M.obj.MT ≤ accessible C

end Framed

/-- A tensor subquotient in the two exact fiber functors. The final
identity is the Lie algebra form of faithfully flat descent for the
Tannakian groups. The numerical assertion uses only this presentation. -/
structure Presentation (M N : Framed F) where
  word : Word
  rank : ℕ
  maps : Diagram F (word.eval M.obj.comparison M.obj.iso).tensor (tangent M.obj.MT)
    N.obj.comparison (Fin rank)
  image : maps.onQuot.range = tangent N.obj.MT

namespace Presentation
variable {M N : Framed F} (p : Presentation M N)

abbrev op := Operation.eval M.obj.iso p.word

/-- Pointwise comparison after scalar extension, expressed for a single
choice of Betti frames at that embedding. The matrices c and d are the
Betti maps at the embedding. The intermediate object has comparison H. -/
def Natural : Prop :=
  ∀ e : F →+* ℂ,
    ∃ (H : Sq (Fin p.rank))
      (c : Matrix (p.word.eval M.obj.comparison M.obj.iso).carrier (Fin p.rank) ℚ)
      (d : Matrix N.index (Fin p.rank) ℚ),
      Function.Injective c.mulVecLin ∧
      p.op.act (M.comparisonAt e) * betti c = p.maps.a.map e * H ∧
      N.comparisonAt e * betti d = p.maps.t.map e * H

theorem at_embeddings (h : p.Natural) :
    AtEmbeddings p.maps (p.op.fibers M.fiber) N.fiber := by
  rintro e _ G ⟨A,hA,rfl⟩ hG
  obtain ⟨H,c,d,hc,a,b⟩ := h e
  have ha : Rebase (M.comparisonAt e) A := hA
  have hg : Rebase (N.comparisonAt e) G := hG
  exact ⟨H,rebase_square (ha.word M.obj.iso p.word) hg hc a b⟩

include p in
theorem lower {C : M.Marking} (inc : M.Inclusion C) : N.Lower := by
  obtain ⟨S,periods,action⟩ := p.maps.realize
  have b := S.period_bound M.obj.iso C.change inc
  rw [periods,action,p.image] at b
  exact b

theorem differential [FinTrdeg ℚ F] (h : p.Natural)
    {C : M.Marking} (inc : M.Inclusion C) (G : N.Marking) : N.Inclusion G := by
  unfold Framed.Inclusion
  rw [← p.image]
  exact descend_marked p.maps p.op C G M.obj.iso (p.at_embeddings h) inc

end Presentation

end Periods.Realization.Geometric
