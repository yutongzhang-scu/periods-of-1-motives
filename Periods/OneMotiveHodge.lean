import Periods.LastBlock

/-!
# The two extreme pieces of a 1-motive Hodge structure

The complex Deligne splitting of a 1-motive has four possible types
`(0,0)`, `(-1,0)`, `(0,-1)`, and `(-1,-1)`.  This file records the
consequences of that four-piece decomposition used in the last-block
argument, and constructs the corresponding input to Lemma 5.2.
-/

noncomputable section
open Module
namespace Periods.LastBlock

variable {V A B C D : Type}
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  [AddCommGroup D] [Module ℂ D]

/-- Coordinates in the four possible Deligne summands of a 1-motive. -/
abbrev OneMotiveCoordinates := A × B × C × D

/-- The weight `≤ -1` part in Deligne coordinates. -/
def weightNegOneCoordinates : Submodule ℂ (OneMotiveCoordinates (A := A) (B := B) (C := C) (D := D)) where
  carrier := {x | x.1 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x.1 + y.1 = 0
    rw [hx, hy, zero_add]
  smul_mem' := by
    intro c x hx
    change c • x.1 = 0
    rw [hx, smul_zero]

/-- The weight `-2` part in Deligne coordinates. -/
def weightNegTwoCoordinates : Submodule ℂ (OneMotiveCoordinates (A := A) (B := B) (C := C) (D := D)) where
  carrier := {x | x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2.1 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.1 + y.1 = 0 ∧
      (x.2.1 + y.2.1 = 0 ∧ x.2.2.1 + y.2.2.1 = 0)
    rcases hx with ⟨hx₁, hx₂, hx₃⟩
    rcases hy with ⟨hy₁, hy₂, hy₃⟩
    rw [hx₁, hy₁, zero_add, hx₂, hy₂, zero_add, hx₃, hy₃, zero_add]
    simp
  smul_mem' := by
    intro c x hx
    change c • x.1 = 0 ∧
      (c • x.2.1 = 0 ∧ c • x.2.2.1 = 0)
    rcases hx with ⟨hx₁, hx₂, hx₃⟩
    rw [hx₁, smul_zero, hx₂, smul_zero, hx₃, smul_zero]
    simp

/-- The infinitesimal first Deligne cocharacter, acting by the first Hodge
index.  Its eigenvalue is zero on the `(0,*)` pieces and `-1` on the
`(-1,*)` pieces. -/
def firstCocharacterCoordinates :
    OneMotiveCoordinates (A := A) (B := B) (C := C) (D := D) →ₗ[ℂ]
      OneMotiveCoordinates (A := A) (B := B) (C := C) (D := D) where
  toFun x := (0, -x.2.1, 0, -x.2.2.2)
  map_add' := by
    intro x y
    simp [Prod.mk_add_mk]
    abel_nf
    trivial
  map_smul' := by
    intro c x
    simp [Prod.smul_mk]

theorem firstCocharacterCoordinates_sq :
    (firstCocharacterCoordinates (A := A) (B := B) (C := C) (D := D)).comp
        (firstCocharacterCoordinates (A := A) (B := B) (C := C) (D := D)) =
      -(firstCocharacterCoordinates (A := A) (B := B) (C := C) (D := D)) := by
  apply LinearMap.ext
  intro x
  rcases x with ⟨a, b, c, d⟩
  simp [firstCocharacterCoordinates]

/-- A vector space together with its four Deligne summands. -/
structure OneMotiveHodgeData where
  coordinates : V ≃ₗ[ℂ] OneMotiveCoordinates (A := A) (B := B) (C := C) (D := D)

namespace OneMotiveHodgeData

variable (H : OneMotiveHodgeData (V := V) (A := A) (B := B) (C := C) (D := D))

/-- The weight filtration terms needed in Lemma 5.2. -/
def W₁ : Submodule ℂ V :=
  (weightNegOneCoordinates (A := A) (B := B) (C := C) (D := D)).comap
    H.coordinates.toLinearMap

def W₂ : Submodule ℂ V :=
  (weightNegTwoCoordinates (A := A) (B := B) (C := C) (D := D)).comap
    H.coordinates.toLinearMap

/-- The first infinitesimal Deligne cocharacter on the original space. -/
def Z : End ℂ V :=
  H.coordinates.symm.toLinearMap.comp
    ((firstCocharacterCoordinates (A := A) (B := B) (C := C) (D := D)).comp
      H.coordinates.toLinearMap)

theorem W₂_le_W₁ : H.W₂ ≤ H.W₁ := by
  intro v hv
  change H.coordinates v ∈ weightNegTwoCoordinates (A := A) (B := B) (C := C) (D := D) at hv
  change H.coordinates v ∈ weightNegOneCoordinates (A := A) (B := B) (C := C) (D := D)
  exact hv.1

theorem Z_sq (v : V) : H.Z (H.Z v) = -H.Z v := by
  have hcoord (u : V) : H.coordinates (H.Z u) =
      firstCocharacterCoordinates (H.coordinates u) := by
    simp [Z]
  apply H.coordinates.injective
  calc
    H.coordinates (H.Z (H.Z v)) =
        firstCocharacterCoordinates (firstCocharacterCoordinates (H.coordinates v)) := by
      rw [hcoord, hcoord]
    _ = -firstCocharacterCoordinates (H.coordinates v) := by
      have h := congrArg
        (fun f : OneMotiveCoordinates (A := A) (B := B) (C := C) (D := D) →ₗ[ℂ]
            OneMotiveCoordinates (A := A) (B := B) (C := C) (D := D) =>
          f (H.coordinates v))
        (firstCocharacterCoordinates_sq (A := A) (B := B) (C := C) (D := D))
      simpa using h
    _ = H.coordinates (-H.Z v) := by
      rw [map_neg, hcoord]

theorem Z_into_W₁ (v : V) : H.Z v ∈ H.W₁ := by
  have hcoord : H.coordinates (H.Z v) =
      firstCocharacterCoordinates (H.coordinates v) := by
    simp [Z]
  change H.coordinates (H.Z v) ∈
    weightNegOneCoordinates (A := A) (B := B) (C := C) (D := D)
  rw [hcoord]
  change (firstCocharacterCoordinates (H.coordinates v)).1 = 0
  rfl

theorem Z_eq_neg_on_W₂ {v : V} (hv : v ∈ H.W₂) : H.Z v = -v := by
  have hcoord : H.coordinates (H.Z v) =
      firstCocharacterCoordinates (H.coordinates v) := by
    simp [Z]
  apply H.coordinates.injective
  change H.coordinates v ∈ weightNegTwoCoordinates
      (A := A) (B := B) (C := C) (D := D) at hv
  rcases hv with ⟨hA, hB, hC⟩
  rw [hcoord, map_neg]
  change (0, -(H.coordinates v).2.1, 0, -(H.coordinates v).2.2.2) =
    (-(H.coordinates v).1, -(H.coordinates v).2.1,
      -(H.coordinates v).2.2.1, -(H.coordinates v).2.2.2)
  simp [hA, hB, hC]

end OneMotiveHodgeData

/-- Lie-algebra data preserving the two weight steps of a 1-motive.  The
three Hodge-index properties required by Lemma 5.2 are derived from the
four-piece Deligne decomposition, rather than postulated separately. -/
structure OneMotiveLieData (H : OneMotiveHodgeData
    (V := V) (A := A) (B := B) (C := C) (D := D)) where
  J : Submodule ℂ (End ℂ V)
  bracket : ∀ X ∈ J, ∀ Y ∈ J, X * Y - Y * X ∈ J
  stable₁ : ∀ X ∈ J, ∀ v ∈ H.W₁, X v ∈ H.W₁
  stable₂ : ∀ X ∈ J, ∀ v ∈ H.W₂, X v ∈ H.W₂
  contains_cocharacter : H.Z ∈ J

/-- Instantiate the abstract last-block setup from the actual four-piece
Hodge decomposition and a weight-preserving Lie algebra. -/
def OneMotiveLieData.toSetup {H : OneMotiveHodgeData
    (V := V) (A := A) (B := B) (C := C) (D := D)}
    (L : OneMotiveLieData H) : Setup V where
  W₁ := H.W₁
  W₂ := H.W₂
  nested := H.W₂_le_W₁
  J := L.J
  bracket := L.bracket
  stable₁ := L.stable₁
  stable₂ := L.stable₂
  Z := H.Z
  mem := L.contains_cocharacter
  indices := H.Z_sq
  lattice := H.Z_into_W₁
  torus := fun _ hv => H.Z_eq_neg_on_W₂ hv

end Periods.LastBlock

