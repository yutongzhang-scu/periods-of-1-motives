import Periods.GraphContinuation
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # A single tuple of definition for finitely many objects and maps

One enlarges the tuple of definition by a transcendence basis and the
entries of the finitely many chosen matrices. The tuple is in the
defining field itself. Its affine locus is taken over the rationals.
All relevant specializations in the complement of a countable family
of proper analytic subsets extend to embeddings of the ground field.
-/
noncomputable section
open Matrix Filter Topology MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
namespace Periods.Realization.Affine

variable {F : Ground} {ι : Type}
def asComplex (b : ι → F) : ι → ℂ := fun i => b i

/-- A finite list of scalar parameters sufficient for the given data.
Redundancies are allowed. -/
structure Parameters (F : Ground) where
  index : Type
  [finite : Fintype index]
  b : index → F
  algebraic : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range b)) F

attribute [instance] Parameters.finite Parameters.algebraic

theorem parameters [FinTrdeg ℚ F] {α : Type} [Fintype α] (u : α → F) :
    ∃ p : Parameters F, ∃ j : α → p.index, ∀ i, p.b (j i) = u i := by
  obtain ⟨s,hs⟩ := exists_finset_isTranscendenceBasis ℚ F
  let b : (↥s ⊕ α) → F := Sum.elim ((↑) : s → F) u
  let J := IntermediateField.adjoin ℚ (Set.range b)
  let L := IntermediateField.adjoin ℚ (Set.range ((↑) : s → F))
  have le : L ≤ J := IntermediateField.adjoin.mono _ _ _ (by
    rintro _ ⟨i,rfl⟩
    exact ⟨.inl i,rfl⟩)
  let : Algebra L J := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsScalarTower L J F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic L F := hs.isAlgebraic_field
  exact ⟨⟨_,b,Algebra.IsAlgebraic.tower_top (K := L) J⟩,Sum.inr,fun _ => rfl⟩

namespace Parameters
variable (p : Parameters F)
abbrev ring := Algebra.adjoin ℚ (Set.range p.b)
abbrev field := IntermediateField.adjoin ℚ (Set.range p.b)

def gen (i : p.index) : p.ring := ⟨p.b i,Algebra.subset_adjoin ⟨i,rfl⟩⟩

def project : MvPolynomial p.index ℚ →ₐ[ℚ] p.ring := aeval p.gen

theorem include_project (g : MvPolynomial p.index ℚ) :
    (p.project g : F) = aeval p.b g := by
  have e : p.ring.val.comp p.project = aeval p.b := by
    ext i
    simp [project,gen]
  exact DFunLike.congr_fun e g

theorem onto : Function.Surjective p.project := by
  rintro ⟨v,hv⟩
  have h : v ∈ (aeval (R := ℚ) p.b).range := by
    rw [MvPolynomial.aeval_range]
    exact hv
  obtain ⟨g,hg⟩ := h
  exact ⟨g,Subtype.ext ((p.include_project g).trans hg)⟩

instance countable : Countable p.ring := by
  have : Countable (MvPolynomial p.index ℚ) := Cardinal.mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  exact Function.Surjective.countable p.onto

theorem overC (g : MvPolynomial p.index ℚ) :
    (algebraMap p.ring F (p.project g) : ℂ) = aeval (asComplex p.b) g := by
  have h : (IsScalarTower.toAlgHom ℚ F ℂ).comp (aeval p.b) = aeval (asComplex p.b) := by
    ext i
    simp [asComplex]
  change ((p.project g : F) : ℂ) = _
  rw [p.include_project]
  exact DFunLike.congr_fun h g

def InLocus (t : p.index → ℂ) : Prop :=
  ∀ g : MvPolynomial p.index ℚ, aeval (asComplex p.b) g = 0 → aeval t g = 0

theorem relation {t : p.index → ℂ} (h : p.InLocus t) :
    RingHom.ker p.project.toRingHom ≤ RingHom.ker (aeval t : MvPolynomial p.index ℚ →ₐ[ℚ] ℂ).toRingHom := by
  intro g hg
  change p.project g = 0 at hg
  apply h
  rw [← p.overC,hg,map_zero]
  rfl

def specialize (t : p.index → ℂ) (h : p.InLocus t) : p.ring →ₐ[ℚ] ℂ :=
  AlgHom.liftOfSurjective p.project p.onto (aeval t) (p.relation h)

theorem spec (t : p.index → ℂ) (h : p.InLocus t) (g : MvPolynomial p.index ℚ) :
    p.specialize t h (p.project g) = aeval t g :=
  AlgHom.liftOfSurjective_apply _ _ _ _ _

theorem spec_gen (t : p.index → ℂ) (h : p.InLocus t) (i : p.index) :
    p.specialize t h (p.gen i) = t i := by
  simpa [project] using p.spec t h (X i)

theorem extends_to_embedding (t : p.index → ℂ) (h : p.InLocus t)
    (avoid : ∀ g : MvPolynomial p.index ℚ, aeval (asComplex p.b) g ≠ 0 → aeval t g ≠ 0) :
    ∃ e : F →+* ℂ, ∀ i, e (p.b i) = t i := by
  have inj : Function.Injective (p.specialize t h).toRingHom := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨g,rfl⟩ := p.onto v
    change p.specialize t h (p.project g) = 0 at hv
    rw [p.spec] at hv
    have he := not_ne_iff.mp (mt (avoid g) (not_not.mpr hv))
    rw [← p.overC] at he
    exact Subtype.ext (Subtype.ext he)
  obtain ⟨e,he⟩ := Branch.extend (K := p.field) (F := F) _ inj
  exact ⟨e,fun i => (he (p.gen i)).trans (p.spec_gen t h i)⟩

end Parameters
end Periods.Realization.Affine
