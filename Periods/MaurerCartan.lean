import Periods.Matrices
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing

/-!
# The Maurer--Cartan closure calculation from §2

This module isolates the algebraic step used in `mttransport`: for a
matrix-valued Maurer--Cartan form, the constant matrices in its image are
closed under commutators. The geometric argument producing the form and the
generic vector-field lifts is handled by the caller.
-/

noncomputable section
open Matrix
namespace Periods

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  [CharZero k] [CharZero K]
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Apply a field derivation entrywise to a square matrix. -/
def dmat (D : Derivation k K K) (A : Matrix n n K) : Matrix n n K := A.map D

omit [CharZero k] [CharZero K] [DecidableEq n] in
theorem dmat_mul (D : Derivation k K K) (A B : Matrix n n K) :
    dmat D (A * B) = dmat D A * B + A * dmat D B := by
  ext i j
  simp only [dmat, Matrix.map_apply, Matrix.mul_apply, map_sum, Matrix.add_apply,
    Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  rw [add_comm, mul_comm (B l j)]

omit [CharZero k] [CharZero K] [Fintype n] [DecidableEq n] in
theorem dmat_lie (D E : Derivation k K K) (A : Matrix n n K) :
    dmat ⁅D, E⁆ A = dmat D (dmat E A) - dmat E (dmat D A) := by
  ext i j
  simp [dmat, Derivation.commutator_apply]

/-- The logarithmic derivative of an invertible comparison matrix. -/
def frameMaurerCartan (P : Matrix n n K) :
    Derivation k K K →ₗ[K] Matrix n n K where
  toFun D := P⁻¹ * dmat D P
  map_add' D E := by
    ext i j
    simp only [dmat, Matrix.map_apply, Matrix.mul_apply, Derivation.add_apply,
      Matrix.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  map_smul' c D := by
    ext i j
    change (∑ x, P⁻¹ i x * (c * D (P x j))) =
      c * ∑ x, P⁻¹ i x * D (P x j)
    calc
      (∑ x, P⁻¹ i x * (c * D (P x j))) =
          ∑ x, c * (P⁻¹ i x * D (P x j)) := by
            apply Finset.sum_congr rfl
            intro x hx
            ring
      _ = c * ∑ x, P⁻¹ i x * D (P x j) :=
        (Finset.mul_sum Finset.univ _ c).symm

omit [CharZero k] [CharZero K] in
/-- The logarithmic derivative satisfies the Maurer--Cartan equation,
proved from the derivation law and invertibility of the frame. -/
theorem frameMaurerCartan_equation (P : Matrix n n K) (hP : IsUnit P.det)
    (D E : Derivation k K K) :
    frameMaurerCartan P ⁅D, E⁆ =
      dmat D (frameMaurerCartan P E) - dmat E (frameMaurerCartan P D) +
        frameMaurerCartan P D * frameMaurerCartan P E -
          frameMaurerCartan P E * frameMaurerCartan P D := by
  have cancel (X : Matrix n n K) : P⁻¹ * (P * X) = X :=
    Matrix.nonsing_inv_mul_cancel_left P X hP
  have hD : dmat D P = P * frameMaurerCartan P D := by
    simpa [frameMaurerCartan] using
      (Matrix.mul_nonsing_inv_cancel_left P (dmat D P) hP).symm
  have hE : dmat E P = P * frameMaurerCartan P E := by
    simpa [frameMaurerCartan] using
      (Matrix.mul_nonsing_inv_cancel_left P (dmat E P) hP).symm
  calc
    frameMaurerCartan P ⁅D, E⁆ = P⁻¹ *
        (dmat D (dmat E P) - dmat E (dmat D P)) := by
          simp [frameMaurerCartan, dmat_lie]
    _ = P⁻¹ * (dmat D (P * frameMaurerCartan P E) -
          dmat E (P * frameMaurerCartan P D)) := by rw [hE, hD]
    _ = dmat D (frameMaurerCartan P E) - dmat E (frameMaurerCartan P D) +
          frameMaurerCartan P D * frameMaurerCartan P E -
            frameMaurerCartan P E * frameMaurerCartan P D := by
          rw [dmat_mul, dmat_mul, hD, hE]
          simp only [Matrix.mul_assoc]
          simp only [Matrix.mul_sub, Matrix.mul_add, cancel]
          noncomm_ring

/-- A matrix-valued one-form satisfying the Maurer--Cartan equation. -/
structure MaurerCartanForm (k K : Type) [Field k] [Field K] [Algebra k K]
    [CharZero k] [CharZero K] (n : Type) [Fintype n] [DecidableEq n] where
  form : Derivation k K K →ₗ[K] Matrix n n K
  equation : ∀ D E : Derivation k K K,
    form ⁅D, E⁆ = dmat D (form E) - dmat E (form D) +
      form D * form E - form E * form D

/-- A frame-defined form is a Maurer--Cartan form, with no equation assumed
as input. -/
def frameMaurerCartanForm (P : Matrix n n K) (hP : IsUnit P.det) :
    MaurerCartanForm k K n := by
  refine ⟨frameMaurerCartan P, ?_⟩
  intro D E
  exact frameMaurerCartan_equation P hP D E

namespace MaurerCartanForm

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  [CharZero k] [CharZero K]
variable {n : Type} [Fintype n] [DecidableEq n]
  (M : MaurerCartanForm k K n)

/-- A constant matrix is in the image if it is the value of the one-form
on some rational/algebraic vector field. -/
def HasConstantValue (A : Matrix n n k) : Prop :=
  ∃ D : Derivation k K K, M.form D = A.map (algebraMap k K)

/-- The constant matrices attained by a Maurer--Cartan form form a
linear subspace over the field of constants. -/
def constantImage : Submodule k (Matrix n n k) where
  carrier := {A | M.HasConstantValue A}
  zero_mem' := by
    refine ⟨0, ?_⟩
    ext i j
    simp [Matrix.map_apply]
  add_mem' := by
    rintro A B ⟨D, hD⟩ ⟨E, hE⟩
    refine ⟨D + E, ?_⟩
    rw [map_add, hD, hE]
    ext i j
    simp [Matrix.map_apply]
  smul_mem' := by
    rintro c A ⟨D, hD⟩
    refine ⟨(algebraMap k K c) • D, ?_⟩
    rw [map_smul, hD]
    ext i j
    simp [Matrix.map_apply, map_mul]

theorem constant_value_commutator {A B : Matrix n n k}
    (hA : M.HasConstantValue A) (hB : M.HasConstantValue B) :
    M.HasConstantValue (A * B - B * A) := by
  obtain ⟨D, hD⟩ := hA
  obtain ⟨E, hE⟩ := hB
  refine ⟨⁅D, E⁆, ?_⟩
  rw [M.equation, hD, hE]
  ext i j
  simp [dmat, Matrix.map_apply, Matrix.mul_apply, map_sum, map_sub, map_mul]

/-- The image subspace is closed under the matrix commutator. -/
theorem constantImage_commutator {A B : Matrix n n k}
    (hA : A ∈ M.constantImage) (hB : B ∈ M.constantImage) :
    A * B - B * A ∈ M.constantImage :=
  M.constant_value_commutator hA hB

/-- The Maurer--Cartan image, equipped with its induced Lie-subalgebra
structure. This packages the bracket-closure calculation in the form used
when comparing the differential image with algebraic group Lie algebras. -/
def constantImageLie : LieSubalgebra k (Matrix n n k) where
  toSubmodule := M.constantImage
  lie_mem' := by
    intro A B hA hB
    change A * B - B * A ∈ M.constantImage
    exact M.constantImage_commutator hA hB

@[simp]
theorem constantImageLie_toSubmodule :
    M.constantImageLie.toSubmodule = M.constantImage := rfl

end MaurerCartanForm
end Periods
