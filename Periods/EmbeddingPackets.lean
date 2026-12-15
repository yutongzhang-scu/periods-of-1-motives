import Periods.HeightProfile
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Mass of a packet under extension of number fields

All extensions of every embedding in a packet are retained. Counting
these in each fiber proves mass invariance. Passing to infinite places
can only increase the mass if the packet was not conjugation-stable.
-/
noncomputable section
open Module NumberField
namespace Periods.Arithmetic

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]

abbrev Emb (F : Type) [Field F] := F →+* ℂ
def mass (s : Finset (Emb F)) : ℝ := s.card / Heights.degree F

theorem mass_pos {s : Finset (Emb F)} (h : s.Nonempty) : 0 < mass s :=
  div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr h)) (Heights.degree_pos _)

open scoped Classical in
def places (s : Finset (Emb F)) : Finset (InfinitePlace F) := s.image InfinitePlace.mk

theorem count_places (s : Finset (Emb F)) : mass s * Heights.degree F ≤ weight (places s) := by
  classical
  rw [mass,div_mul_cancel₀ _ (Heights.degree_pos F).ne', weight]
  have h : Set.MapsTo InfinitePlace.mk (s : Set (Emb F)) (places s : Set (InfinitePlace F)) :=
    fun _ ha => Finset.mem_image_of_mem _ ha
  rw [Finset.card_eq_sum_card_fiberwise h,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro v _
  apply Nat.cast_le.mpr
  rw [← InfinitePlace.card_filter_mk_eq]
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩

omit [NumberField F] in
theorem small_places {s : Finset (Emb F)} {x : F} {C : ℝ}
    (h : ∀ e ∈ s, ‖e x‖ ≤ C) : ∀ v ∈ places s, v x ≤ C := by
  classical
  intro v hv
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
  exact h e he

variable [Algebra F L]

def restrict (F : Type) [Field F] [Algebra F L] (e : Emb L) : Emb F :=
  e.comp (algebraMap F L)

open scoped Classical in
def lifts (L : Type) [Field L] [NumberField L] [Algebra F L] (s : Finset (Emb F)) :
    Finset (Emb L) := Finset.univ.filter (fun e => restrict F e ∈ s)

omit [NumberField F] in
theorem lift_mem {s : Finset (Emb F)} {e : Emb L} : e ∈ lifts L s ↔ restrict F e ∈ s := by
  classical
  simp [lifts]

open scoped Classical in
theorem fiber_count (e : Emb F) :
    (Finset.univ.filter fun t : Emb L => restrict F t = e).card = finrank F L := by
  let : Algebra F ℂ := e.toAlgebra
  let b : {t : Emb L // restrict F t = e} ≃ (L →ₐ[F] ℂ) := {
    toFun t := { t.val with commutes' := fun a => DFunLike.congr_fun t.property a }
    invFun t := ⟨t.toRingHom, RingHom.ext t.commutes⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr b, AlgHom.card]

theorem count_lifts (s : Finset (Emb F)) :
    (lifts L s).card = s.card * finrank F L := by
  classical
  have h : Set.MapsTo (restrict F) (lifts L s : Set (Emb L)) (s : Set (Emb F)) :=
    fun _ ht => lift_mem.mp ht
  rw [Finset.card_eq_sum_card_fiberwise h]
  calc
    _ = ∑ _ ∈ s, finrank F L := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← fiber_count e]
      congr 1
      ext t
      simp only [Finset.mem_filter,lift_mem,Finset.mem_univ,true_and]
      exact and_iff_right_of_imp (fun eq => eq.symm ▸ he)
    _ = _ := by simp

theorem mass_lifts (s : Finset (Emb F)) : mass (lifts L s) = mass s := by
  have h : (finrank F L : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [mass,mass,count_lifts,Heights.degree,Heights.degree,← finrank_mul_finrank ℚ F L,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ h]

theorem lift_weight (s : Finset (Emb F)) :
    mass s * Heights.degree L ≤ weight (places (lifts L s)) := by
  simpa only [mass_lifts] using count_places (lifts L s)

end Periods.Arithmetic
