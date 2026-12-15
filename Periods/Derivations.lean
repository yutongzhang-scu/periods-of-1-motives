import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Generic tangent vectors and transcendence degree (§6)

We work at the generic point with values in ℂ. Restricting an ambient
ℚ-derivation to the coordinate field plays the role of the tangent map.
Only an *upper* bound for the dimension of this space is needed.
-/

noncomputable section
open Algebra Module Polynomial Cardinal

namespace Periods

section Constants

variable {E : Type} [Field E] [CharZero E] [Algebra E ℂ]

/-- Constants are closed under field generation, including inversion. -/
theorem zero_on_adjoin (D : Derivation ℚ E ℂ) {s : Set E}
    (hs : ∀ x ∈ s, D x = 0) {x : E} (hx : x ∈ IntermediateField.adjoin ℚ s) :
    D x = 0 := by
  refine IntermediateField.adjoin_induction ℚ (p := fun t _ => D t = 0) hs
    D.map_algebraMap ?_ ?_ ?_ hx
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro a _ ha
    by_cases h : a = 0
    · simp [h]
    have he := D.leibniz a a⁻¹
    rw [mul_inv_cancel₀ h, D.map_one_eq_zero, ha, smul_zero, add_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left h
  · intro a b _ _ ha hb
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]

/-- Enlarge the scalars of a derivation once it annihilates the new scalars. -/
def overConstants (D : Derivation ℚ E ℂ) (L : IntermediateField ℚ E)
    (h : ∀ a : L, D a = 0) : Derivation L E ℂ where
  toFun := D
  map_add' := D.map_add
  map_smul' a b := by
    change D ((a : E) * b) = a • D b
    rw [D.leibniz, h a, smul_zero, add_zero]
    rfl
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

/-- Differentiate a separable equation over the constants. -/
theorem zero_of_separable (D : Derivation ℚ E ℂ) (L : IntermediateField ℚ E)
    (h : ∀ a : L, D a = 0) (x : E) (hx : IsSeparable L x) : D x = 0 := by
  let d := overConstants D L h
  have eqn := d.map_aeval (minpoly L x) x
  rw [minpoly.aeval, map_zero] at eqn
  exact (smul_eq_zero.mp eqn.symm).resolve_left
    (Polynomial.Separable.aeval_derivative_ne_zero hx (minpoly.aeval L x))

/-- In characteristic zero a derivation vanishing on a transcendence
basis vanishes on the entire field. -/
theorem zero_of_basis {ι : Type} {b : ι → E} (hb : IsTranscendenceBasis ℚ b)
    (D : Derivation ℚ E ℂ) (h : ∀ i, D (b i) = 0) : D = 0 := by
  let L := IntermediateField.adjoin ℚ (Set.range b)
  have : Algebra.IsAlgebraic L E := hb.isAlgebraic_field
  have hc : ∀ a : L, D a = 0 :=
    fun a => zero_on_adjoin D (s := Set.range b) (by rintro _ ⟨i, rfl⟩; exact h i) a.2
  exact Derivation.ext fun x =>
    zero_of_separable D L hc x (Algebra.IsSeparable.isSeparable L x)

/-- Coordinates of a tangent vector on a chosen tuple. -/
def onTuple {ι : Type} (b : ι → E) : Derivation ℚ E ℂ →ₗ[ℂ] (ι → ℂ) where
  toFun D i := D (b i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onTuple_injective {ι : Type} {b : ι → E} (hb : IsTranscendenceBasis ℚ b) :
    Function.Injective (onTuple b) := by
  intro D D' e
  apply sub_eq_zero.mp
  apply zero_of_basis hb
  intro i
  exact sub_eq_zero.mpr (congrFun e i)

end Constants

/-- Dimension bound without assuming finite transcendence degree.
The hypothesis is a linear injection, not a dimension inequality. -/
theorem dimension_le_trdeg {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Type} [Field E] [CharZero E] [Algebra E ℂ]
    (f : V →ₗ[ℂ] Derivation ℚ E ℂ) (hf : Function.Injective f) :
    (finrank ℂ V : Cardinal) ≤ trdeg ℚ E := by
  by_cases h : trdeg ℚ E < ℵ₀
  · let : FinTrdeg ℚ E := FinTrdeg.of_trdeg h
    obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis ℚ E
    have hle := LinearMap.finrank_le_finrank_of_injective
      (f := (onTuple ((↑) : s → E)).comp f) ((onTuple_injective hs).comp hf)
    rw [finrank_pi] at hle
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
    exact Nat.cast_le.mpr hle
  · exact Cardinal.natCast_le_aleph0.trans (le_of_not_gt h)

/-- §6. Split the surjection, then restrict the resulting section.
This realizes the factorization through the image of the tangent map. -/
theorem bound_of_kernel {T V : Type} [AddCommGroup T] [Module ℂ T]
    [AddCommGroup V] [Module ℂ V] {E : Type} [Field E] [CharZero E] [Algebra E ℂ]
    (du : T →ₗ[ℂ] Derivation ℚ E ℂ) (q : T →ₗ[ℂ] V)
    (hq : Function.Surjective q) (hk : ∀ t, du t = 0 → q t = 0) :
    (finrank ℂ V : Cardinal) ≤ trdeg ℚ E := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have he (v) : q (s v) = v := LinearMap.congr_fun hs v
  apply dimension_le_trdeg (du.comp s)
  intro x y hxy
  have hz := hk (s x - s y) (by rw [map_sub]; exact sub_eq_zero.mpr hxy)
  rwa [map_sub, he, he, sub_eq_zero] at hz

end Periods
