import Periods.Derivations
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The field of periods (§1 and §6)

All fields are actual subfields of ℂ with the canonical copy of ℚ.
Absolute transcendence degree always takes values in cardinals.
-/

noncomputable section
open Algebra Module Cardinal IntermediateField
namespace Periods

abbrev Ground := IntermediateField ℚ ℂ

/-- Relative algebraic closure in the fixed ambient field. -/
def closedBase (F : Ground) : Ground := (algebraicClosure F ℂ).restrictScalars ℚ

theorem le_closedBase (F : Ground) : F ≤ closedBase F :=
  fun x h => (algebraicClosure F ℂ).algebraMap_mem ⟨x, h⟩

theorem closedBase_mono {F K : Ground} (h : F ≤ K) :
    closedBase F ≤ closedBase K := by
  let : Algebra F K := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower F K ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact algebraicClosure.le_restrictScalars F K ℂ

theorem trdeg_mono {F K : Ground} (h : F ≤ K) :
    trdeg ℚ F ≤ trdeg ℚ K :=
  trdeg_le_of_injective (IntermediateField.inclusion h)
    (IntermediateField.inclusion_injective h)

@[simp] theorem trdeg_closedBase (F : Ground) : trdeg ℚ (closedBase F) = trdeg ℚ F := by
  change trdeg ℚ (algebraicClosure F ℂ) = _
  rw [← trdeg_add_eq ℚ F, trdeg_eq_zero (R := F) (A := algebraicClosure F ℂ), add_zero]

variable {ι κ : Type}

/-- The scalar entries of a comparison matrix. -/
def entries (P : Matrix ι κ ℂ) : Set ℂ := Set.range fun i : ι × κ => P i.1 i.2

/-- The field F(P) obtained by adjoining all the entries, viewed over ℚ. -/
def periodField (F : Ground) (P : Matrix ι κ ℂ) : Ground :=
  (IntermediateField.adjoin F (entries P)).restrictScalars ℚ

theorem base_le_periodField (F : Ground) (P : Matrix ι κ ℂ) : F ≤ periodField F P :=
  fun _ h => (IntermediateField.adjoin F (entries P)).algebraMap_mem ⟨_, h⟩

theorem entry_mem (F : Ground) (P : Matrix ι κ ℂ) (i : ι) (j : κ) :
    P i j ∈ periodField F P :=
  IntermediateField.subset_adjoin F (entries P) ⟨(i, j), rfl⟩

theorem periodField_le {F K : Ground} {P : Matrix ι κ ℂ}
    (h : F ≤ K) (hp : ∀ i j, P i j ∈ K) : periodField F P ≤ K := by
  change IntermediateField.adjoin F (entries P) ≤ IntermediateField.extendScalars h
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨⟨i,j⟩, rfl⟩
  exact hp i j

theorem periodField_mono {F K : Ground} (h : F ≤ K) (P : Matrix ι κ ℂ) :
    periodField F P ≤ periodField K P :=
  periodField_le (h.trans (base_le_periodField K P)) (entry_mem K P)

/-- Algebraic extensions commute with adjoining the comparison matrix up
to algebraicity. This includes K₀ over the field of the parameters. -/
theorem periodField_algebraic {F K : Ground} (h : K ≤ closedBase F) (P : Matrix ι κ ℂ) :
    periodField K P ≤ closedBase (periodField F P) :=
  periodField_le (h.trans (closedBase_mono (base_le_periodField F P)))
    fun i j => le_closedBase _ (entry_mem F P i j)

theorem trdeg_periodField_algebraic {F K : Ground} (h₁ : F ≤ K) (h₂ : K ≤ closedBase F)
    (P : Matrix ι κ ℂ) : trdeg ℚ (periodField K P) = trdeg ℚ (periodField F P) := by
  apply le_antisymm _ (trdeg_mono (periodField_mono h₁ P))
  exact (trdeg_mono (periodField_algebraic h₂ P)).trans_eq (trdeg_closedBase _)

/-- The field-theoretic step in Corollary 6.1, with no finiteness assumption. -/
@[simp] theorem trdeg_periodField_closedBase (F : Ground) (P : Matrix ι κ ℂ) :
    trdeg ℚ (periodField (closedBase F) P) = trdeg ℚ (periodField F P) :=
  trdeg_periodField_algebraic (le_closedBase F) le_rfl P

/-- Every element obtained by adjoining the periods to an algebraic extension
of the parameter field is algebraic over the original period field. This is
the field-theoretic content of the reduction from `K₀(P)` to `F(P)` in the
last corollary of the paper. -/
theorem periodField_element_algebraic {F K : Ground} (hK : K ≤ closedBase F)
    (P : Matrix ι κ ℂ) {x : ℂ} (hx : x ∈ periodField K P) :
    IsAlgebraic (periodField F P) x := by
  exact (mem_algebraicClosure_iff).mp (periodField_algebraic hK P hx)

/-- The lower bound for the algebraic closure of a parameter field descends
to the original field, since adjoining the periods gives an algebraic
extension. -/
theorem lower_bound_descends_from_closedBase (F : Ground) (P : Matrix ι κ ℂ)
    (d : ℕ)
    (h : (d : Cardinal) ≤ trdeg ℚ (periodField (closedBase F) P)) :
    (d : Cardinal) ≤ trdeg ℚ (periodField F P) := by
  rw [← trdeg_periodField_closedBase F P]
  exact h

/-- The infinite transcendence degree case of Theorem 1.1. -/
theorem infinite_base (F : Ground) (P : Matrix ι κ ℂ) (d : ℕ)
    (h : ¬ FinTrdeg ℚ F) : (d : Cardinal) ≤ trdeg ℚ (periodField F P) :=
  Cardinal.natCast_le_aleph0.trans
    ((le_of_not_gt (mt FinTrdeg.of_trdeg h)).trans (trdeg_mono (base_le_periodField F P)))

/-- With an algebraic ground field the torsor upper bound and the
absolute lower bound are over the same field up to algebraicity. -/
theorem equality_of_torsor (F : Ground) [Algebra.IsAlgebraic ℚ F]
    (P : Matrix ι κ ℂ) (d : ℕ) (lo : (d : Cardinal) ≤ trdeg ℚ (periodField F P))
    (hi : trdeg F (IntermediateField.adjoin F (entries P)) ≤ (d : Cardinal)) :
    trdeg ℚ (periodField F P) = d := by
  apply le_antisymm _ lo
  change trdeg ℚ (IntermediateField.adjoin F (entries P)) ≤ _
  rw [← trdeg_add_eq ℚ F, trdeg_eq_zero (R := ℚ) (A := F), zero_add]
  exact hi

end Periods
