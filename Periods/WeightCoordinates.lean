import Periods.LieGenerators
import Periods.PolynomialFrame

/-! # The extreme block in an adapted marking

The two extra Tate summands can be present in the high and low
weight steps. Their zero coordinates in the central element follow
from preservation of the summands. Allowing the entire extreme
block as the ambiguity space also works in the central lemma.
-/
noncomputable section
open Module Matrix MvPolynomial Real NumberField
namespace Periods.Packet
open Weights Orbit
variable {m : Type} [Fintype m] [DecidableEq m] {w : Weights (m → ℂ)}
local notation "E" => End ℂ (m → ℂ)

structure Adapted (w : Weights (m → ℂ)) where
  high : Set m
  low : Set m
  first : ∀ v, v ∈ w.W₁ ↔ ∀ i ∈ high, v i = 0
  last : ∀ v, v ∈ w.W₂ ↔ ∀ i ∉ low, v i = 0

namespace Adapted
variable (p : Adapted w)
def extreme : Set (m × m) := {a | a.1 ∈ p.low ∧ a.2 ∈ p.high}

theorem matrix_unit (i : p.extreme) :
    LinearMap.toMatrix'.symm (Matrix.single i.val.1 i.val.2 1) ∈ w.central := by
  constructor
  · intro v
    rw [p.last]
    intro j hj
    have h : i.val.1 ≠ j := fun e => hj (e ▸ i.property.1)
    change (Matrix.single i.val.1 i.val.2 (1:ℂ) *ᵥ v) j = 0
    simp [Matrix.mulVec,dotProduct,h]
  · intro v hv
    have h := (p.first v).mp hv _ i.property.2
    change Matrix.single i.val.1 i.val.2 (1:ℂ) *ᵥ v = 0
    funext j
    simp [Matrix.mulVec,dotProduct,Matrix.single_apply,ite_and,h]

theorem off (a : E) (ha : a ∈ w.central) (i j : m) (h : (i,j) ∉ p.extreme) :
    LinearMap.toMatrix' a i j = 0 := by
  rw [LinearMap.toMatrix'_apply]
  by_cases e : i ∈ p.low
  · have hj : j ∉ p.high := fun z => h ⟨e,z⟩
    have hz : (Pi.single j 1 : m → ℂ) ∈ w.W₁ := by
      rw [p.first]
      intro k hk
      exact Pi.single_eq_of_ne (fun e : k = j => hj (e ▸ hk)) _
    rw [ha.2 _ hz]
    rfl
  · exact (p.last _).mp (ha.1 _) i e

def unitVector (i : p.extreme) (q : m × m) : ℤ := if i.val = q then 1 else 0

omit [Fintype m] in
theorem unitBound (i : p.extreme) (q : m × m) : ‖p.unitVector i q‖ ≤ 1 := by
  unfold unitVector
  split <;> simp

def ofZ (f : m × m → ℤ) : E := fromEntries (fun q => (f q : ℂ))

theorem ofZ_coord (f : m × m → ℤ) (i j : m) :
    LinearMap.toMatrix' (ofZ f) i j = f (i,j) := by
  have e : vector (LinearMap.toMatrix' (ofZ f)) = (fun q => (f q : ℂ)) :=
    fromEntries.symm_apply_apply _
  exact congrFun e (i,j)

theorem unit_spec (i : p.extreme) : ofZ (p.unitVector i) =
    LinearMap.toMatrix'.symm (Matrix.single i.val.1 i.val.2 1) := by
  apply LinearMap.toMatrix'.injective
  rw [LinearEquiv.apply_symm_apply]
  apply Matrix.ext
  intro a b
  rw [ofZ_coord,Matrix.single_apply]
  simp [unitVector,Prod.ext_iff]

theorem span : Submodule.span ℂ (Set.range (fun i => ofZ (p.unitVector i))) = w.central := by
  let A := Submodule.span ℂ (Set.range (fun i => ofZ (p.unitVector i)))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ofZ (p.unitVector i) ∈ w.central
    rw [p.unit_spec]
    exact p.matrix_unit _
  intro a ha
  let M := LinearMap.toMatrix' a
  have eq : a = LinearMap.toMatrix'.symm M := (LinearEquiv.symm_apply_apply _ _).symm
  rw [eq,Matrix.matrix_eq_sum_single M,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  by_cases h : (i,j) ∈ p.extreme
  · have ht : ofZ (p.unitVector ⟨(i,j),h⟩) ∈ A := Submodule.subset_span (Set.mem_range_self _)
    rw [p.unit_spec] at ht
    have hs := A.smul_mem (M i j) ht
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one] at hs
    exact hs
  · have e : M i j = 0 := p.off a ha i j h
    rw [e,Matrix.single_zero,map_zero]
    exact Submodule.zero_mem _
end Adapted

open Heights
variable {R : Type} [Field R] [NumberField R] {b : ℝ}

theorem integer_height (R : Type) [Field R] [NumberField R] (z : ℤ) :
    height (z:R) ≤ ‖z‖ := by
  apply (Profile.infinity_fits R _ (norm_nonneg z)).height_le
  constructor
  · intro v
    change v (z:R) ≤ exp ‖z‖
    rw [← InfinitePlace.norm_embedding_eq,map_intCast,Complex.norm_intCast,← Int.norm_eq_abs]
    linarith [Real.add_one_le_exp ‖z‖]
  · intro v
    change v (z:R) ≤ exp 0
    rw [exp_zero]
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    exact hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)

theorem constant_bits (d : ℕ) (hb : 1 ≤ b) (hd : Heights.degree R ≤ b) (z : ℤ) (h : ‖z‖ ≤ b) :
    Sheet.Bits b (C (z:R) : MvPolynomial (Fin d) R) := by
  classical
  refine ⟨hd,by rw [totalDegree_C,Nat.cast_zero]; exact zero_le_one.trans hb,?_,?_⟩
  · rw [support_C]
    split <;> simp [hb,zero_le_one.trans hb]
  · intro j hj
    have e : j = 0 := Finset.mem_singleton.mp (support_monomial_subset hj)
    subst j
    rw [coeff_C]
    simpa using (integer_height R z).trans h

end Periods.Packet
