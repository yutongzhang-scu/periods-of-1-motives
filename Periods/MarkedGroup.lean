import Periods.MatrixGroup
import Periods.SquareZero

/-! # The Hodge group in marked endomorphism coordinates

Comparison between invertible endomorphisms and the coordinate matrix
model, including integration of central directions of a one-motive.
-/
noncomputable section
open Module
namespace Periods.Transport
variable {m ι : Type} [Fintype m] [DecidableEq m] {Y : ι → Sq m}
local notation "EndV" => End ℂ (m → ℂ)
local notation "AutV" => (EndV)ˣ

/-- The ideal of polynomial relations on the group in Betti coordinates. -/
def groupRelations (J : Subgroup AutV) : Ideal (MatrixLocus.Pol m) :=
  MatrixLocus.vanishing ((fun g : AutV => LinearMap.toMatrix' g.val) '' (J : Set AutV))

def markedGroup (Y : ι → Sq m) : Subgroup AutV :=
  (HodgeWords.group Y).comap (Units.map
    (LinearMap.toMatrixAlgEquiv' : EndV ≃ₐ[ℂ] Sq m).toMonoidHom)

theorem marked_mem {g : AutV} : g ∈ markedGroup Y ↔
    HodgeWords.satisfies Y (LinearMap.toMatrix' g.val) := Iff.rfl

theorem marked_defining (sq : ∀ i, Y i * Y i = -Y i) :
    groupRelations (markedGroup Y) = HodgeWords.closureIdeal Y := by
  rw [← HodgeWords.defining Y sq]
  unfold groupRelations
  congr 1
  ext A
  let e : EndV ≃ₐ[ℂ] Sq m := LinearMap.toMatrixAlgEquiv'
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨Units.map e.toMonoidHom g,hg,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    let u := Units.map e.symm.toMonoidHom g
    have eq : LinearMap.toMatrix' u.val = g.val := e.apply_symm_apply _
    refine ⟨u,marked_mem.mpr ?_,eq⟩
    rw [eq]
    exact hg

/-- Equality of marked algebraic groups gives the two data needed below.
The equation ideal alone does not characterize a nonclosed subgroup. -/
def IsMarked (J : Subgroup AutV) (Y : ι → Sq m) : Prop :=
  J = markedGroup Y ∧ ∀ i, Y i * Y i = -Y i

theorem IsMarked.relations {J : Subgroup (End ℂ (m → ℂ))ˣ} (h : IsMarked J Y) :
    groupRelations J = HodgeWords.closureIdeal Y :=
  (congrArg groupRelations h.1).trans (marked_defining h.2)

theorem IsMarked.integrate {J : Subgroup (End ℂ (m → ℂ))ˣ} (h : IsMarked J Y) (s : LastBlock.Setup (m → ℂ))
    (realize : ∀ a ∈ s.J, LinearMap.toMatrix' a ∈ MatrixLocus.tangent (groupRelations J))
    (a : EndV) (ha : a ∈ s.d) (haJ : a ∈ s.J) : s.unipotent a ha ∈ J := by
  have sq : LinearMap.toMatrix' a * LinearMap.toMatrix' a = 0 := by
    rw [← LinearMap.toMatrix'_mul,s.square_zero ha ha,map_zero]
  have ht := realize _ haJ
  rw [h.relations] at ht
  rw [h.1,marked_mem]
  change HodgeWords.satisfies Y (LinearMap.toMatrix' (1 + a))
  rw [map_add,LinearMap.toMatrix'_one]
  simpa only [HodgeWords.satisfies,one_smul] using HodgeWords.integrate (Y := Y) sq ht 1

end Periods.Transport
